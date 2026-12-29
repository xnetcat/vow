//! The IR's data types, with the sizes of their values and where their parts lie in memory
//! (docs/LANGUAGE.md 9.3). A type of `n` declarations can have `2^n` parts (`type B { b(x: A, y: A) }`
//! and so on), so all of it is computed once, from that of the types of the fields, when the type is added.
//!
//! A type has one layout, wherever its values are: in an array, in a block of their own or inside of
//! another value. Code that is given an address and a type (`f.to` of `holes.rs`, a function that
//! borrows, another thread) does not know what is around it. The layout is that of the declaration:
//! two types with different arguments of which one can stand for the other, `Array(Below(3), k)` and
//! `Array(Below(n), k)`, have the same number here and so the same layout.
//!
//! - **Tight.** A number of which the declaration says that it fits takes one, two or four bytes
//!   (`small.rs`), a `Bool` one, and so does the word that says which constructor it is. Parts are put where
//!   they leave no gap: from a multiple of 8 on the largest first, behind something smaller the largest one
//!   that may stand there.
//!   So does an `f64` of which the declaration says that it is an `f32`: four bytes.
//! - **Loose.** Every part has words of 8 bytes, in the order of the declaration.
//!
//! A type is tight if that takes less memory: a smaller value, or for one that lives in a block of its own a
//! smaller block. Otherwise nothing would be gained, and words are moved two at a time.

use vow_ir::{PrimOp, Ty, TypeDef, TypeId};

use crate::rt::block_of;

/// How a number, a truth value or the number of a constructor lies in memory: its bytes, and what the rest of
/// the word is when it is read.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Cell {
    U8,
    U16,
    U32,
    I8,
    I16,
    I32,
    /// An `f64` that is equal to a binary32 number, as that one.
    F32,
    /// 64 bits, those of an `f64` too.
    Word,
}

impl Cell {
    /// That of a number or a truth value on its own.
    pub(crate) fn natural(ty: Ty) -> Cell {
        if ty == Ty::Bool {
            Cell::U8
        } else {
            Cell::Word
        }
    }

    /// The smallest one that holds all numbers from `lo` to `hi`.
    pub(crate) fn of(lo: i64, hi: i64) -> Cell {
        let holds = |c: &Cell| c.range().0 <= lo && hi <= c.range().1;
        [Cell::U8, Cell::I8, Cell::U16, Cell::I16, Cell::U32, Cell::I32].into_iter().find(holds).unwrap_or(Cell::Word)
    }

    pub(crate) fn range(self) -> (i64, i64) {
        match self {
            Cell::U8 => (0, u8::MAX.into()),
            Cell::U16 => (0, u16::MAX.into()),
            Cell::U32 => (0, u32::MAX.into()),
            Cell::I8 => (i8::MIN.into(), i8::MAX.into()),
            Cell::I16 => (i16::MIN.into(), i16::MAX.into()),
            Cell::I32 => (i32::MIN.into(), i32::MAX.into()),
            Cell::F32 | Cell::Word => (i64::MIN, i64::MAX),
        }
    }

    pub(crate) fn bytes(self) -> i64 {
        match self {
            Cell::U8 | Cell::I8 => 1,
            Cell::U16 | Cell::I16 => 2,
            Cell::U32 | Cell::I32 | Cell::F32 => 4,
            Cell::Word => 8,
        }
    }

    pub(crate) fn load(self) -> PrimOp {
        match self {
            Cell::U8 => PrimOp::Load8,
            Cell::U16 => PrimOp::Load16U,
            Cell::U32 => PrimOp::Load32U,
            Cell::I8 => PrimOp::Load8S,
            Cell::I16 => PrimOp::Load16,
            Cell::I32 => PrimOp::Load32,
            Cell::F32 => PrimOp::FLoad32,
            Cell::Word => PrimOp::Load64,
        }
    }

    pub(crate) fn store(self) -> PrimOp {
        match self {
            Cell::U8 | Cell::I8 => PrimOp::Store8,
            Cell::U16 | Cell::I16 => PrimOp::Store16,
            Cell::U32 | Cell::I32 => PrimOp::Store32,
            Cell::F32 => PrimOp::FStore32,
            Cell::Word => PrimOp::Store64,
        }
    }
}

/// Where a field is in a value, in bytes from its start.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Place {
    pub at: i64,
    /// How it is stored if it is one number, a truth value or the number of a constructor
    /// ([`Types::cell`]); `None`: as every value of its type.
    pub cell: Option<Cell>,
}

pub(crate) struct Layout {
    /// How the number of the constructor is stored, at the start; `None` when there is one constructor.
    pub tag: Option<Cell>,
    /// The fields of each constructor.
    pub fields: Vec<Vec<Place>>,
    bytes: i64,
    align: i64,
    /// How the only part of a value is stored where the value is on its own.
    cell: Option<Cell>,
    /// A value has a pointer to a block that belongs to it: such values live in blocks.
    in_blocks: bool,
}

/// What the declaration says about the memory of a type.
#[derive(Default)]
pub(crate) struct Declared {
    /// For each field that exists at run time how the number in it can be stored; [`Cell::Word`] says nothing.
    pub cells: Vec<Vec<Cell>>,
    /// Its values are made to be in blocks.
    pub in_blocks: bool,
}

#[derive(Default)]
pub(crate) struct Types {
    defs: Vec<TypeDef>,
    layouts: Vec<Layout>,
    /// How many slots of 8 bytes a value takes in the program, as the backends flatten it, always
    /// with a tag: at most `MAX_VALUE_SLOTS`.
    slots: Vec<u64>,
}

/// The next multiple of `to`, a power of two.
fn rounded(n: i64, to: i64) -> i64 {
    (n + to - 1) & -to
}

/// A part of a value that gets a place: its bytes, what its address is a multiple of, and how it is stored.
#[derive(Clone, Copy)]
struct Part {
    bytes: i64,
    align: i64,
    cell: Option<Cell>,
}

impl Part {
    fn of(cell: Cell) -> Part {
        Part { bytes: cell.bytes(), align: cell.bytes(), cell: Some(cell) }
    }

    /// In words of its own.
    fn loose(self) -> Part {
        Part { bytes: rounded(self.bytes, 8), align: 8, cell: self.cell.map(|_| Cell::Word) }
    }
}

/// The places of `parts` behind the first `from` bytes, and where the last of them ends.
fn placed(parts: &[Part], from: i64) -> (Vec<Place>, i64) {
    let mut places = vec![Place { at: from, cell: None }; parts.len()];
    let mut left: Vec<usize> = (0..parts.len()).filter(|i| parts[*i].bytes > 0).collect();
    let mut end = from;
    while !left.is_empty() {
        // The first of those with the largest alignment that may stand here.
        let here = left.iter().filter(|i| end % parts[**i].align == 0).map(|i| parts[*i].align).max();
        let Some(align) = here else {
            let least = left.iter().map(|i| parts[*i].align).min().unwrap_or(8);
            end = rounded(end, least);
            continue;
        };
        let k = left.iter().position(|i| parts[*i].align == align).unwrap_or(0);
        let i = left.remove(k);
        places[i].at = end;
        end += parts[i].bytes;
    }
    for (place, part) in places.iter_mut().zip(parts) {
        place.cell = part.cell;
    }
    (places, end)
}

/// The layout with these parts for each constructor.
fn laid_out(ctors: &[Vec<Part>], tag: Option<Cell>, in_blocks: bool) -> Layout {
    let from = tag.map_or(0, Cell::bytes);
    let (fields, ends): (Vec<_>, Vec<_>) = ctors.iter().map(|parts| placed(parts, from)).unzip();
    let align = ctors.iter().flatten().filter(|p| p.bytes > 0).map(|p| p.align).chain([from]).max().unwrap_or(1).max(1);
    let bytes = rounded(ends.into_iter().max().unwrap_or(from), align);
    let mut parts = ctors.iter().flatten().filter(|p| p.bytes > 0);
    let cell = match (tag, parts.next(), parts.next()) {
        (Some(tag), None, _) => Some(tag),
        (None, Some(part), None) => part.cell,
        _ => None,
    };
    Layout { tag, fields, bytes, align, cell, in_blocks }
}

impl Types {
    /// Adds `def`, whose fields have types that are there. `None` when a value of it is larger
    /// than the backends allow.
    pub(crate) fn add(&mut self, def: TypeDef, declared: &Declared) -> Option<TypeId> {
        let of_fields = |fields: &[Ty]| fields.iter().map(|f| self.value_slots(*f)).sum();
        let slots = 1 + def.ctors.iter().map(|c| of_fields(&c.fields)).max().unwrap_or(0);
        if slots > vow_backend::limits::MAX_VALUE_SLOTS {
            return None;
        }
        let id = TypeId(u32::try_from(self.defs.len()).ok()?);
        self.layouts.push(self.layout_of(&def, declared));
        self.slots.push(slots);
        self.defs.push(def);
        Some(id)
    }

    fn layout_of(&self, def: &TypeDef, declared: &Declared) -> Layout {
        let part = |c: usize, i: usize, ty: Ty| match declared.cells.get(c).and_then(|f| f.get(i)) {
            Some(cell) if *cell != Cell::Word => Part::of(*cell),
            _ => Part { bytes: self.bytes(ty), align: self.align(ty), cell: self.cell(ty) },
        };
        let parts = |(c, ctor): (usize, &vow_ir::CtorDef)| ctor.fields.iter().enumerate().map(|(i, ty)| part(c, i, *ty)).collect();
        let tight: Vec<Vec<Part>> = def.ctors.iter().enumerate().map(parts).collect();
        let loose: Vec<Vec<Part>> = tight.iter().map(|c| c.iter().map(|p| p.loose()).collect()).collect();
        let tag = (def.ctors.len() != 1).then(|| Cell::of(0, def.ctors.len() as i64 - 1));
        let inner = |ty: &Ty| matches!(ty, Ty::Data(t) if self.layouts[t.0 as usize].in_blocks);
        let in_blocks = declared.in_blocks || def.ctors.iter().flat_map(|c| &c.fields).any(inner);
        let tight = laid_out(&tight, tag, in_blocks);
        let loose = laid_out(&loose, tag.map(|_| Cell::Word), in_blocks);
        let room = |l: &Layout| if in_blocks { block_of(l.bytes) } else { l.bytes };
        if room(&tight) < room(&loose) {
            tight
        } else {
            loose
        }
    }

    pub(crate) fn layout(&self, t: TypeId) -> &Layout {
        &self.layouts[t.0 as usize]
    }

    /// The bytes that a value of `ty` takes in memory.
    pub(crate) fn bytes(&self, ty: Ty) -> i64 {
        match ty {
            Ty::I64 | Ty::F64 => 8,
            Ty::Bool => 1,
            Ty::Unit => 0,
            Ty::Data(t) => self.layout(t).bytes,
            Ty::V128 => 16,
            Ty::V256 => 32,
        }
    }

    /// What the address of one is a multiple of.
    fn align(&self, ty: Ty) -> i64 {
        match ty {
            Ty::Bool | Ty::Unit => 1,
            Ty::Data(t) => self.layout(t).align,
            // Vectors are read and written at any address.
            Ty::I64 | Ty::F64 | Ty::V128 | Ty::V256 => 8,
        }
    }

    /// How a value of `ty` is stored on its own if it is one number, a truth value or the number of a constructor.
    pub(crate) fn cell(&self, ty: Ty) -> Option<Cell> {
        match ty {
            Ty::I64 => Some(Cell::Word),
            Ty::Bool => Some(Cell::U8),
            Ty::Data(t) => self.layout(t).cell,
            Ty::F64 | Ty::Unit | Ty::V128 | Ty::V256 => None,
        }
    }

    /// The number of slots a value of `ty` takes in the program.
    pub(crate) fn value_slots(&self, ty: Ty) -> u64 {
        match ty {
            Ty::I64 | Ty::Bool | Ty::F64 => 1,
            Ty::Unit => 0,
            Ty::Data(t) => self.slots[t.0 as usize],
            Ty::V128 => 2,
            Ty::V256 => 4,
        }
    }

    pub(crate) fn into_defs(self) -> Vec<TypeDef> {
        self.defs
    }
}

impl std::ops::Deref for Types {
    type Target = [TypeDef];

    fn deref(&self) -> &[TypeDef] {
        &self.defs
    }
}

#[cfg(test)]
mod tests;
