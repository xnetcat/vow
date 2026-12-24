//! The IR's data types, with the sizes of their values. A type of `n` declarations can have
//! `2^n` parts (`type B { b(x: A, y: A) }` and so on), so each size is computed once, from those
//! of the types of the fields, when the type is added.

use vow_ir::{Ty, TypeDef, TypeId};

#[derive(Default)]
pub(crate) struct Types {
    defs: Vec<TypeDef>,
    /// The size of each in memory and in the program.
    sizes: Vec<Size>,
}

/// How many slots of 8 bytes a value takes: at most `MAX_VALUE_SLOTS`.
#[derive(Clone, Copy)]
struct Size {
    /// In memory, where only a type with several constructors has a tag (`rt.rs`).
    memory: u64,
    /// As the backends flatten it: with a tag always.
    value: u64,
}

/// Whether values of the type `def` have a tag in memory.
pub(crate) fn tagged(def: &TypeDef) -> bool {
    def.ctors.len() != 1
}

impl Types {
    /// Adds `def`, whose fields have types that are there. `None` when a value of it is larger
    /// than the backends allow.
    pub(crate) fn add(&mut self, def: TypeDef) -> Option<TypeId> {
        let most = |size: fn(Size) -> u64| {
            let of_fields = |fields: &[Ty]| fields.iter().map(|f| self.slots(*f, size)).sum();
            def.ctors.iter().map(|c| of_fields(&c.fields)).max().unwrap_or(0)
        };
        let size = Size { memory: u64::from(tagged(&def)) + most(|s| s.memory), value: 1 + most(|s| s.value) };
        if size.value > vow_backend::limits::MAX_VALUE_SLOTS {
            return None;
        }
        let id = TypeId(u32::try_from(self.defs.len()).ok()?);
        self.sizes.push(size);
        self.defs.push(def);
        Some(id)
    }

    /// The number of slots a value of `ty` takes in memory.
    pub(crate) fn memory_slots(&self, ty: Ty) -> i64 {
        self.slots(ty, |s| s.memory) as i64
    }

    /// The number of slots a value of `ty` takes in the program.
    pub(crate) fn value_slots(&self, ty: Ty) -> u64 {
        self.slots(ty, |s| s.value)
    }

    fn slots(&self, ty: Ty, size: fn(Size) -> u64) -> u64 {
        match ty {
            Ty::I64 | Ty::Bool | Ty::F64 => 1,
            Ty::Unit => 0,
            Ty::Data(t) => size(self.sizes[t.0 as usize]),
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
mod tests {
    use super::*;
    use vow_backend::limits::MAX_VALUE_SLOTS;
    use vow_ir::CtorDef;

    fn def(ctors: &[&[Ty]]) -> TypeDef {
        TypeDef { name: "T".into(), ctors: ctors.iter().map(|f| CtorDef { name: "c".into(), fields: f.to_vec() }).collect() }
    }

    fn sizes(types: &Types, id: TypeId) -> (i64, u64) {
        (types.memory_slots(Ty::Data(id)), types.slots(Ty::Data(id), |s| s.value))
    }

    #[test]
    fn a_value_is_as_large_as_its_largest_constructor() {
        let mut types = Types::default();
        let pair = types.add(def(&[&[Ty::I64, Ty::Unit, Ty::F64]])).unwrap();
        assert_eq!(sizes(&types, pair), (2, 3));
        let sum = types.add(def(&[&[], &[Ty::Bool, Ty::Data(pair)], &[Ty::Data(pair)]])).unwrap();
        assert_eq!(sizes(&types, sum), (4, 5));
        let unit = types.add(def(&[&[]])).unwrap();
        assert_eq!(sizes(&types, unit), (0, 1));
        assert_eq!(types.add(def(&[])).map(|t| sizes(&types, t)), Some((1, 1)));
    }

    /// `2^900` parts, and one slot more for each level: a walk over the parts would not end.
    #[test]
    fn a_type_with_a_tree_of_parts_has_its_size_at_once() {
        let mut types = Types::default();
        let mut last = types.add(def(&[&[], &[Ty::I64]])).unwrap();
        for _ in 0..900 {
            last = types.add(def(&[&[Ty::Data(last)], &[Ty::Data(last)]])).unwrap();
        }
        assert_eq!(sizes(&types, last), (902, 902));
    }

    #[test]
    fn a_type_over_the_limit_of_the_backends_is_not_added() {
        let mut types = Types::default();
        let most = usize::try_from(MAX_VALUE_SLOTS).unwrap() - 1;
        assert!(types.add(def(&[&vec![Ty::I64; most + 1]])).is_none());
        assert_eq!(types.len(), 0);
        let largest = types.add(def(&[&vec![Ty::I64; most]])).unwrap();
        assert_eq!(sizes(&types, largest), (most as i64, MAX_VALUE_SLOTS));
        assert!(types.add(def(&[&[Ty::Data(largest)]])).is_none());
        // What the backends refuse and what is refused here is the same.
        let program = |def: TypeDef| vow_ir::Program {
            types: vec![def],
            funcs: vec![vow_ir::Func { name: "main".into(), params: 0, locals: vec![], ret: Ty::I64, body: vow_ir::Expr::Int(0) }],
            main: vow_ir::FuncId(0),
            imports: vec![],
            exports: vec![],
            data: vec![],
        };
        assert!(vow_backend::validate(&program(def(&[&vec![Ty::I64; most]]))).is_ok());
        assert!(vow_backend::validate(&program(def(&[&vec![Ty::I64; most + 1]]))).is_err());
    }
}
