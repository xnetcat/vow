use super::*;
use vow_backend::limits::MAX_VALUE_SLOTS;
use vow_ir::CtorDef;

fn def(ctors: &[&[Ty]]) -> TypeDef {
    TypeDef { name: "T".into(), ctors: ctors.iter().map(|f| CtorDef { name: "c".into(), fields: f.to_vec() }).collect() }
}

fn add(types: &mut Types, ctors: &[&[Ty]]) -> Option<TypeId> {
    types.add(def(ctors), &Declared::default())
}

/// A type of numbers that `cell` holds.
fn small(types: &mut Types, cell: Cell) -> Ty {
    let ty = if cell == Cell::F32 { Ty::F64 } else { Ty::I64 };
    Ty::Data(types.add(def(&[&[ty]]), &Declared { cells: vec![vec![cell]], in_blocks: false }).unwrap())
}

fn sizes(types: &Types, id: TypeId) -> (i64, u64) {
    (types.bytes(Ty::Data(id)), types.value_slots(Ty::Data(id)))
}

fn at(types: &Types, id: TypeId, ctor: usize) -> Vec<i64> {
    types.layout(id).fields[ctor].iter().map(|p| p.at).collect()
}

/// Every part of a type with the bytes it takes: within the value, at a multiple of its size, and on no other part.
fn check(types: &Types, id: TypeId) {
    let layout = types.layout(id);
    let bytes = types.bytes(Ty::Data(id));
    for (c, places) in types[id.0 as usize].ctors.iter().zip(&layout.fields) {
        let mut parts: Vec<(i64, i64)> = layout.tag.map(|t| (0, t.bytes())).into_iter().collect();
        for (f, p) in c.fields.iter().zip(places) {
            let size = p.cell.map_or(types.bytes(*f), Cell::bytes);
            assert_eq!(p.at % types.align(*f), 0, "{:?}", types[id.0 as usize]);
            assert_eq!(p.cell.is_some(), types.cell(*f).is_some());
            if size > 0 {
                parts.push((p.at, p.at + size));
            }
        }
        parts.sort_unstable();
        assert!(parts.windows(2).all(|w| w[0].1 <= w[1].0), "{parts:?}");
        assert!(parts.iter().all(|p| p.1 <= bytes), "{parts:?} in {bytes}");
    }
}

#[test]
fn a_value_is_as_large_as_its_largest_constructor() {
    let mut types = Types::default();
    let pair = add(&mut types, &[&[Ty::I64, Ty::Unit, Ty::F64]]).unwrap();
    assert_eq!(sizes(&types, pair), (16, 3));
    let sum = add(&mut types, &[&[], &[Ty::I64, Ty::Data(pair)], &[Ty::Data(pair)]]).unwrap();
    assert_eq!(sizes(&types, sum), (32, 5));
    let unit = add(&mut types, &[&[]]).unwrap();
    assert_eq!(sizes(&types, unit), (0, 1));
    assert_eq!(add(&mut types, &[]).map(|t| sizes(&types, t)), Some((1, 1)));
}

/// What gains nothing has the layout that everything had once: words in the order of the declaration.
#[test]
fn a_type_that_would_not_get_smaller_keeps_whole_words() {
    let mut types = Types::default();
    let u8 = small(&mut types, Cell::U8);
    assert_eq!(types.bytes(u8), 1);
    let one = add(&mut types, &[&[u8, Ty::I64]]).unwrap();
    assert_eq!((sizes(&types, one).0, at(&types, one, 0)), (16, vec![0, 8]));
    assert_eq!(types.layout(one).fields[0][0].cell, Some(Cell::Word));
    let option = add(&mut types, &[&[], &[Ty::I64]]).unwrap();
    assert_eq!((sizes(&types, option).0, types.layout(option).tag), (16, Some(Cell::Word)));
    let two = add(&mut types, &[&[u8, Ty::I64, Ty::Bool]]).unwrap();
    assert_eq!((sizes(&types, two).0, at(&types, two, 0)), (16, vec![8, 0, 9]));
}

#[test]
fn small_parts_stand_where_they_leave_no_gap() {
    let mut types = Types::default();
    let [u8, u16, u32, i8] = [Cell::U8, Cell::U16, Cell::U32, Cell::I8].map(|c| small(&mut types, c));
    let rgb = add(&mut types, &[&[u8, u8, u8]]).unwrap();
    assert_eq!((sizes(&types, rgb).0, at(&types, rgb, 0)), (3, vec![0, 1, 2]));
    let token = add(&mut types, &[&[u8, u32, u32]]).unwrap();
    assert_eq!((sizes(&types, token).0, at(&types, token, 0)), (12, vec![8, 0, 4]));
    // Behind the number of the constructor what fits there, then the larger ones.
    let sum = add(&mut types, &[&[Ty::I64, u32, u16, i8], &[], &[Ty::Data(rgb), Ty::F64]]).unwrap();
    assert_eq!((sizes(&types, sum).0, at(&types, sum, 0), at(&types, sum, 2)), (16, vec![8, 4, 2, 1], vec![1, 8]));
    let colour = add(&mut types, &[&[], &[], &[]]).unwrap();
    assert_eq!((sizes(&types, colour).0, types.cell(Ty::Data(colour))), (1, Some(Cell::U8)));
    for t in [rgb, token, sum, colour] {
        check(&types, t);
    }
    // More constructors than a byte has numbers.
    let many = add(&mut types, &vec![&[] as &[Ty]; 300]).unwrap();
    assert_eq!((sizes(&types, many).0, types.layout(many).tag), (2, Some(Cell::U16)));
    let two = add(&mut types, &vec![&[] as &[Ty]; 256]).unwrap();
    assert_eq!(types.layout(two).tag, Some(Cell::U8));
}

/// `{ number of the constructor, colour, key, two blocks }` takes a block of 48 bytes either way.
#[test]
fn a_value_in_a_block_is_tight_if_the_block_gets_smaller() {
    let mut types = Types::default();
    let node = |types: &mut Types, fields: &[Ty]| {
        let id = types.add(def(&[&[], fields]), &Declared { cells: vec![], in_blocks: true }).unwrap();
        types.layout(id).tag
    };
    assert_eq!(node(&mut types, &[Ty::Bool, Ty::I64, Ty::I64, Ty::I64]), Some(Cell::Word));
    assert_eq!(node(&mut types, &[Ty::Bool, Ty::I64, Ty::I64, Ty::I64, Ty::I64]), Some(Cell::U8));
}

#[test]
fn a_cell_holds_the_numbers_of_its_range() {
    for (lo, hi, cell) in [
        (0, 255, Cell::U8),
        (-1, 127, Cell::I8),
        (-1, 128, Cell::I16),
        (-128, -128, Cell::I8),
        (0, 256, Cell::U16),
        (0, 65536, Cell::U32),
        (-32769, 0, Cell::I32),
        (0, 1 << 32, Cell::Word),
        (-1, 1 << 31, Cell::Word),
        (i64::MIN, i64::MAX, Cell::Word),
    ] {
        assert_eq!(Cell::of(lo, hi), cell, "{lo}..={hi}");
    }
}

/// Types made at random of those before them: no part lies on another one, and no type gets larger.
#[test]
fn random_types_have_their_parts_apart() {
    let mut seed = 0x9E37_79B9_7F4A_7C15u64;
    let mut below = |n: usize| {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        (seed % n as u64) as usize
    };
    for _ in 0..200 {
        let mut types = Types::default();
        let mut known = vec![Ty::I64, Ty::Bool, Ty::F64, Ty::Unit];
        known.extend([Cell::U8, Cell::I8, Cell::U16, Cell::I16, Cell::U32, Cell::I32, Cell::F32].map(|c| small(&mut types, c)));
        for _ in 0..12 {
            let ctors: Vec<Vec<Ty>> = (0..1 + below(4)).map(|_| (0..below(6)).map(|_| known[below(known.len())]).collect()).collect();
            let refs: Vec<&[Ty]> = ctors.iter().map(Vec::as_slice).collect();
            let id = types.add(def(&refs), &Declared { cells: vec![], in_blocks: below(4) == 0 });
            let Some(id) = id else { continue };
            check(&types, id);
            assert!(types.bytes(Ty::Data(id)) <= 8 * types.value_slots(Ty::Data(id)) as i64);
            known.push(Ty::Data(id));
        }
    }
}

/// `2^900` parts, and one slot more for each level: a walk over the parts would not end.
#[test]
fn a_type_with_a_tree_of_parts_has_its_size_at_once() {
    let mut types = Types::default();
    let mut last = add(&mut types, &[&[], &[Ty::I64]]).unwrap();
    for _ in 0..900 {
        last = add(&mut types, &[&[Ty::Data(last)], &[Ty::Data(last)]]).unwrap();
    }
    assert_eq!(sizes(&types, last), (902 * 8, 902));
}

#[test]
fn a_type_over_the_limit_of_the_backends_is_not_added() {
    let mut types = Types::default();
    let most = usize::try_from(MAX_VALUE_SLOTS).unwrap() - 1;
    assert!(add(&mut types, &[&vec![Ty::I64; most + 1]]).is_none());
    assert_eq!(types.len(), 0);
    let largest = add(&mut types, &[&vec![Ty::I64; most]]).unwrap();
    assert_eq!(sizes(&types, largest), (8 * most as i64, MAX_VALUE_SLOTS));
    assert!(add(&mut types, &[&[Ty::Data(largest)]]).is_none());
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
