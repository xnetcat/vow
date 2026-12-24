//! The flattened value layout shared by both emitters.
//!
//! A value of type `ty` occupies `slots(ty)` consecutive 64-bit slots:
//!
//! - `I64`: 1 slot. `Bool`: 1 slot holding 0 or 1. `Unit`: 0 slots. `F64`: 1 slot holding
//!   its bits. `V128`: 2 slots with its bytes, the lower ones first. `V256`: 4.
//! - `Data(t)`: slot 0 is the constructor number; constructor `c`'s field `j` starts at
//!   slot `field_offset(t, c, j)`, which is `1 +` the slots of fields `0..j`. The size is
//!   `1 +` the largest constructor's field slots. Slots a constructor does not use are 0.
//!
//! An emitter that keeps floats in registers of their own asks for the [`Class`] of each
//! slot. Constructors share slots, so one slot can hold a float in one constructor and an
//! integer in another; it is then an integer slot, and the float in it is its bits.

use crate::limits::MAX_VALUE_SLOTS;
use crate::BackendError;
use vow_ir::{Ty, TypeDef, TypeId};

/// What a slot holds: decides the kind of register it is kept in.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Class {
    Int,
    /// An `F64` in every constructor that uses the slot.
    Float,
    /// Two slots in one register: no slot of a value is this, only what `slp.rs` makes and the vectors of 16
    /// bytes within a function (`simd/lanewise.rs`).
    Pair,
    /// Four slots in one register, as `Pair`. Only x86-64 with AVX2 has such registers.
    Quad,
}

impl Class {
    /// Whether it is several slots in one register.
    pub(crate) fn vector(self) -> bool {
        matches!(self, Class::Pair | Class::Quad)
    }
}

pub(crate) struct Layout {
    /// Slots of `Data(t)`, indexed by `TypeId`.
    type_slots: Vec<u32>,
    /// `offsets[t][c][j]`: first slot of field `j` of constructor `c` of type `t`.
    offsets: Vec<Vec<Vec<u32>>>,
    /// `classes[t][s]`: the class of slot `s` of `Data(t)`.
    classes: Vec<Vec<Class>>,
}

impl Layout {
    /// Computes the layout. Fails if a field mentions a type that is not smaller than its
    /// own (cyclic or out of range) or if a type exceeds `MAX_VALUE_SLOTS`.
    pub(crate) fn new(types: &[TypeDef]) -> Result<Layout, BackendError> {
        let mut layout = Layout { type_slots: Vec::new(), offsets: Vec::new(), classes: Vec::new() };
        for (t, def) in types.iter().enumerate() {
            let mut size: u64 = 1;
            let mut ctor_offsets = Vec::with_capacity(def.ctors.len());
            // Per slot, its class as far as the constructors seen so far use it.
            let mut classes: Vec<Option<Class>> = vec![Some(Class::Int)];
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
                    let at = next as usize;
                    next += u64::from(layout.slots(*field));
                    if next > MAX_VALUE_SLOTS {
                        return Err(too_big(t, def));
                    }
                    if classes.len() < next as usize {
                        classes.resize(next as usize, None);
                    }
                    for (s, slot) in classes[at..next as usize].iter_mut().enumerate() {
                        let class = layout.class(*field, s as u32);
                        *slot = Some(if slot.is_none_or(|c| c == class) { class } else { Class::Int });
                    }
                }
                size = size.max(next);
                ctor_offsets.push(field_offsets);
            }
            layout.type_slots.push(size as u32);
            layout.offsets.push(ctor_offsets);
            layout.classes.push(classes.into_iter().map(|c| c.unwrap_or(Class::Int)).collect());
        }
        Ok(layout)
    }

    /// The number of slots a value of `ty` occupies. `ty` must be in range.
    pub(crate) fn slots(&self, ty: Ty) -> u32 {
        match ty {
            Ty::I64 | Ty::Bool | Ty::F64 => 1,
            Ty::Unit => 0,
            Ty::V128 => 2,
            Ty::V256 => 4,
            Ty::Data(t) => self.type_slots[t.0 as usize],
        }
    }

    /// The class of slot `slot` of a value of `ty`, which has more slots than that.
    pub(crate) fn class(&self, ty: Ty, slot: u32) -> Class {
        match ty {
            Ty::F64 => Class::Float,
            Ty::Data(t) => self.classes[t.0 as usize][slot as usize],
            _ => Class::Int,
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

#[cfg(test)]
mod tests {
    use super::*;
    use vow_ir::CtorDef;

    #[test]
    fn a_slot_is_a_float_slot_when_every_constructor_using_it_agrees() {
        let ctor = |fields: Vec<Ty>| CtorDef { name: "c".into(), fields };
        let types = [
            TypeDef { name: "V".into(), ctors: vec![ctor(vec![Ty::F64, Ty::I64, Ty::F64])] },
            // Slot 1: float in both. 2: float and integer. 3: float in one, unused in the other.
            TypeDef {
                name: "S".into(),
                ctors: vec![ctor(vec![Ty::F64, Ty::F64, Ty::F64]), ctor(vec![Ty::F64, Ty::Bool]), ctor(vec![])],
            },
            // The nested value's slots keep their classes; a mixed slot stays an integer slot.
            TypeDef { name: "N".into(), ctors: vec![ctor(vec![Ty::Unit, Ty::Data(TypeId(1)), Ty::F64])] },
        ];
        let layout = Layout::new(&types).unwrap();
        let classes = |t: u32| (0..layout.slots(Ty::Data(TypeId(t)))).map(|s| layout.class(Ty::Data(TypeId(t)), s)).collect::<Vec<_>>();
        use Class::{Float, Int};
        assert_eq!(classes(0), [Int, Float, Int, Float]);
        assert_eq!(classes(1), [Int, Float, Int, Float]);
        assert_eq!(classes(2), [Int, Int, Float, Int, Float, Float]);
    }
}
