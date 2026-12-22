//! The flattened value layout shared by both emitters.
//!
//! A value of type `ty` occupies `slots(ty)` consecutive 64-bit slots:
//!
//! - `I64`: 1 slot. `Bool`: 1 slot holding 0 or 1. `Unit`: 0 slots.
//! - `Data(t)`: slot 0 is the constructor number; constructor `c`'s field `j` starts at
//!   slot `field_offset(t, c, j)`, which is `1 +` the slots of fields `0..j`. The size is
//!   `1 +` the largest constructor's field slots. Slots a constructor does not use are 0.

use crate::limits::MAX_VALUE_SLOTS;
use crate::BackendError;
use vow_ir::{Ty, TypeDef, TypeId};

pub(crate) struct Layout {
    /// Slots of `Data(t)`, indexed by `TypeId`.
    type_slots: Vec<u32>,
    /// `offsets[t][c][j]`: first slot of field `j` of constructor `c` of type `t`.
    offsets: Vec<Vec<Vec<u32>>>,
}

impl Layout {
    /// Computes the layout. Fails if a field mentions a type that is not smaller than its
    /// own (cyclic or out of range) or if a type exceeds `MAX_VALUE_SLOTS`.
    pub(crate) fn new(types: &[TypeDef]) -> Result<Layout, BackendError> {
        let mut layout = Layout { type_slots: Vec::new(), offsets: Vec::new() };
        for (t, def) in types.iter().enumerate() {
            let mut size: u64 = 1;
            let mut ctor_offsets = Vec::with_capacity(def.ctors.len());
            for ctor in &def.ctors {
                let mut next: u64 = 1;
                let mut field_offsets = Vec::with_capacity(ctor.fields.len());
                for field in &ctor.fields {
                    if let Ty::Data(u) = field {
                        if u.0 as usize >= t {
                            return Err(BackendError::new(format!(
                                "type {} ({}): constructor {} has a field of type {}, \
                                 which is not smaller (types must be acyclic)",
                                t, def.name, ctor.name, u.0
                            )));
                        }
                    }
                    field_offsets.push(next as u32);
                    next += u64::from(layout.slots(*field));
                    if next > MAX_VALUE_SLOTS {
                        return Err(too_big(t, def));
                    }
                }
                size = size.max(next);
                ctor_offsets.push(field_offsets);
            }
            layout.type_slots.push(size as u32);
            layout.offsets.push(ctor_offsets);
        }
        Ok(layout)
    }

    /// The number of slots a value of `ty` occupies. `ty` must be in range.
    pub(crate) fn slots(&self, ty: Ty) -> u32 {
        match ty {
            Ty::I64 | Ty::Bool => 1,
            Ty::Unit => 0,
            Ty::Data(t) => self.type_slots[t.0 as usize],
        }
    }

    /// The first slot of field `field` of constructor `ctor` of type `ty`.
    pub(crate) fn field_offset(&self, ty: TypeId, ctor: u32, field: usize) -> u32 {
        self.offsets[ty.0 as usize][ctor as usize][field]
    }
}

fn too_big(t: usize, def: &TypeDef) -> BackendError {
    BackendError::limit(format!(
        "type {} ({}) flattens to more than {} slots (implementation limit)",
        t, def.name, MAX_VALUE_SLOTS
    ))
}
