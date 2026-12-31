//! `vec.Vec(T)` (docs/LIBRARY.md, section 1): a pointer to a block
//! `[len][cap][element 0]..[element cap-1]`, where `cap >= len` is the number of elements
//! the block can hold. The elements start at offset 16; each takes its flattened value, and
//! at least one byte even when it has none, so that the memory bounds the length. The words
//! from element `len` on are unspecified. A vector that never held anything is the address
//! [`EMPTY_STR`], whose two words are 0 as the length and the capacity of a vector too.

use super::*;

/// The offset of the first element.
const ELEMS: i64 = 16;

/// The capacity of the first block that a push allocates.
const FIRST_CAP: i64 = 4;

/// The most words that `vec.exchange` exchanges without a loop.
const UNROLLED: i64 = 16;
/// Elements of up to so many bytes have one function that makes a vector and one that makes it longer, with the size of an element as an
/// argument. Each would else be called by one `Vec.push` only and become a part of it, which is then too large for the places that push.
const SHARED: i64 = 8;

/// The bytes from one element to the next.
pub(crate) fn vec_stride(types: &Types, elem: Ty) -> i64 {
    types.bytes(elem).max(1)
}

/// The address of element `i` of `v`.
fn at(v: Expr, i: Expr, stride: i64) -> Expr {
    add(add(v, int(ELEMS)), mul(i, int(stride)))
}

impl FnTable {
    /// An empty vector with room for `cap >= 1` elements of `stride` bytes, which is the value of `each`.
    fn vec_alloc(&mut self, cap: Expr, stride: i64, each: Expr) -> Expr {
        let shared = stride <= SHARED;
        let name = if shared { "Vec.alloc".into() } else { format!("Vec.alloc.{stride}") };
        let f = self.memo(&name.clone(), |t, _| {
            let alloc = t.alloc();
            let mut fb = Fb::new(if shared { &[Ty::I64; 2] } else { &[Ty::I64] });
            let (cap, each) = (fb.p(0), if shared { fb.p(1) } else { int(stride) });
            let size = block_size(&mut fb, add(int(ELEMS), mul(cap.clone(), each)));
            let make = fb.let_(Ty::I64, call(alloc, vec![size]), |fb, v| {
                fb.seqs(vec![store(v.clone(), int(0)), store(add(v.clone(), int(8)), cap.clone())], v)
            });
            let fail = oom(&mut fb, Ty::I64);
            // The size of a block for so many small elements is a number, which `rt.alloc` looks at.
            let most = if shared { MAX_REQUEST } else { MAX_REQUEST / stride };
            let body = if_(le(cap, int(most)), make, fail, Ty::I64);
            fb.finish(&name, Ty::I64, body)
        });
        call(f, if shared { vec![cap, each] } else { vec![cap] })
    }

    /// `vec.with_capacity(n)`.
    pub(crate) fn vec_with_capacity(&mut self, types: &Types, elem: Ty) -> FuncId {
        let stride = vec_stride(types, elem);
        let name = format!("Vec.with_capacity.{stride}");
        self.memo(&name.clone(), |t, _| {
            let fb = Fb::new(&[Ty::I64]);
            let n = fb.p(0);
            let made = t.vec_alloc(n.clone(), stride, int(stride));
            let body = if_(lt(int(0), n), made, int(EMPTY_STR), Ty::I64);
            fb.finish(&name, Ty::I64, body)
        })
    }

    /// `v` with room for twice as many elements of `stride` bytes, in its block if that can be made longer, or in a new one.
    fn vec_grow(&mut self, v: Expr, stride: i64) -> Expr {
        let shared = stride <= SHARED;
        let name = if shared { vow_ir::VEC_GROW.into() } else { format!("{}.{stride}", vow_ir::VEC_GROW) };
        let f = self.memo(&name.clone(), |t, _| {
            let (copy, drop) = (t.copy(), t.str_drop());
            let mut fb = Fb::new(if shared { &[Ty::I64; 2] } else { &[Ty::I64] });
            let (v, each) = (fb.p(0), if shared { fb.p(1) } else { int(stride) });
            let cap = max(&mut fb, int(FIRST_CAP), mul(load(add(v.clone(), int(8))), int(2)));
            let body = fb.let_(Ty::I64, cap, |fb, cap| {
                let size = block_size(fb, add(int(ELEMS), mul(cap.clone(), each.clone())));
                fb.let_(Ty::I64, size, |fb, size| {
                    let new = t.vec_alloc(cap.clone(), stride, each.clone());
                    let moved = fb.let_(Ty::I64, new, |fb, new| {
                        fb.let_(Ty::I64, load(v.clone()), |fb, len| {
                            let from = add(v.clone(), int(ELEMS));
                            let to = add(new.clone(), int(ELEMS));
                            let end = add(add(v.clone(), int(ELEMS)), mul(len.clone(), each.clone()));
                            let copied = call(copy, vec![to, from, end]);
                            fb.seqs(vec![store(new.clone(), len), copied, call(drop, vec![v.clone()])], new)
                        })
                    });
                    t.extended(fb, v, size, cap, moved)
                })
            });
            fb.finish(&name, Ty::I64, body)
        });
        call(f, if shared { vec![v, int(stride)] } else { vec![v] })
    }

    /// `vec.push(v, x)`.
    pub(crate) fn vec_push(&mut self, types: &Types, elem: Ty) -> FuncId {
        let name = format!("Vec.push({elem:?})");
        let stride = vec_stride(types, elem);
        self.memo(&name.clone(), |t, _| {
            let mut fb = Fb::new(&[Ty::I64, elem]);
            let (v, x) = (fb.p(0), fb.p(1));
            let body = fb.let_(Ty::I64, len_of(v.clone()), |fb, len| {
                let room = lt(len.clone(), load(add(v.clone(), int(8))));
                let v = if_(room, v.clone(), t.vec_grow(v, stride), Ty::I64);
                fb.let_(Ty::I64, v, |fb, v| {
                    let put = t.store_val(types, elem, at(v.clone(), len.clone(), stride), x);
                    fb.seqs(vec![put, store(v.clone(), add(len, int(1)))], v)
                })
            });
            fb.finish(&name, Ty::I64, body)
        })
    }

    /// `vec.at(v, i)`: the element is loaded; `v` and `i` are expressions without effects.
    pub(crate) fn vec_load(&mut self, types: &Types, elem: Ty, v: Expr, i: Expr) -> Expr {
        self.load_val(types, elem, at(v, i, vec_stride(types, elem)))
    }

    /// Stores `x` as element `i` of `v`; all are expressions without effects.
    pub(crate) fn vec_store(&mut self, types: &Types, elem: Ty, v: Expr, i: Expr, x: Expr) -> Expr {
        self.store_val(types, elem, at(v, i, vec_stride(types, elem)), x)
    }

    /// Exchanges the elements `i` and `j` of `v`.
    pub(crate) fn vec_exchange(&mut self, types: &Types, elem: Ty) -> FuncId {
        let stride = vec_stride(types, elem);
        let name = format!("Vec.exchange.{stride}");
        self.memo(&name.clone(), |t, _| {
            let words = stride / 8;
            let long = (words > UNROLLED).then(|| t.exchange_words());
            // What is left behind the words.
            let small = [Cell::U32, Cell::U16, Cell::U8].into_iter().filter(|c| stride & c.bytes() != 0);
            let small = small.map(|c| (c, stride & -(2 * c.bytes())));
            let mut fb = Fb::new(&[Ty::I64, Ty::I64, Ty::I64]);
            let (v, i, j) = (fb.p(0), fb.p(1), fb.p(2));
            let body = fb.let_(Ty::I64, at(v.clone(), i, stride), |fb, a| {
                fb.let_(Ty::I64, at(v.clone(), j, stride), |fb, b| {
                    let mut each = Vec::new();
                    match long {
                        Some(f) => each.push(call(f, vec![a.clone(), b.clone(), add(a.clone(), int(8 * words))])),
                        None => each.extend((0..words).map(|k| exchange(fb, Cell::Word, &a, &b, 8 * k))),
                    }
                    each.extend(small.map(|(c, at)| exchange(fb, c, &a, &b, at)));
                    fb.seqs(each, v)
                })
            });
            fb.finish(&name, Ty::I64, body)
        })
    }

    /// `rt.exchange(a, b, end) -> Unit`: exchanges the words from `a` below `end` with those
    /// from `b`. The ranges are equal or do not overlap.
    fn exchange_words(&mut self) -> FuncId {
        self.memo("rt.exchange", |_, me| {
            let mut fb = Fb::new(&[Ty::I64, Ty::I64, Ty::I64]);
            let (a, b, end) = (fb.p(0), fb.p(1), fb.p(2));
            let one = exchange(&mut fb, Cell::Word, &a, &b, 0);
            let next = call(me, vec![add(a.clone(), int(8)), add(b, int(8)), end.clone()]);
            let step = fb.seq(one, next);
            let body = if_(lt(a, end), step, Expr::Unit, Ty::Unit);
            fb.finish("rt.exchange", Ty::Unit, body)
        })
    }
}

/// Exchanges what `cell` has at `at` from `a` and from `b`, which may be the same.
fn exchange(fb: &mut Fb, cell: Cell, a: &Expr, b: &Expr, at: i64) -> Expr {
    let (a, b) = (add(a.clone(), int(at)), add(b.clone(), int(at)));
    let load = |p: &Expr| prim(cell.load(), vec![p.clone()]);
    let store = |p: Expr, x: Expr| prim(cell.store(), vec![p, x]);
    fb.let_(Ty::I64, load(&a), |fb, x| fb.let_(Ty::I64, load(&b), |fb, y| fb.seq(store(a, y), store(b, x))))
}
