//! `vec.Vec(T)` (docs/v2/types.md, section 3): a pointer to a block
//! `[len][cap][element 0]..[element cap-1]`, where `cap >= len` is the number of elements
//! the block can hold. The elements start at offset 16; each takes its flattened value, and
//! at least 8 bytes even when it has none, so that the memory bounds the length. The words
//! from element `len` on are unspecified. A vector that never held anything is the address
//! [`EMPTY_STR`], whose two words are 0 as the length and the capacity of a vector too.

use super::*;

/// The offset of the first element.
const ELEMS: i64 = 16;

/// The capacity of the first block that a push allocates.
const FIRST_CAP: i64 = 4;

/// The most words that `vec.exchange` exchanges without a loop.
const UNROLLED: i64 = 16;

/// The bytes from one element to the next.
pub(super) fn vec_stride(types: &[TypeDef], elem: Ty) -> i64 {
    8 * slots(types, elem).max(1)
}

/// The address of element `i` of `v`.
fn at(v: Expr, i: Expr, stride: i64) -> Expr {
    add(add(v, int(ELEMS)), mul(i, int(stride)))
}

impl FnTable {
    /// `Vec.alloc.S(cap) -> Vec`: an empty vector with room for `cap >= 1` elements of `S`
    /// bytes.
    fn vec_alloc(&mut self, stride: i64) -> FuncId {
        let name = format!("Vec.alloc.{stride}");
        self.memo(&name.clone(), |t, _| {
            let alloc = t.alloc();
            let mut fb = Fb::new(&[Ty::I64]);
            let cap = fb.p(0);
            let size = block_size(&mut fb, add(int(ELEMS), mul(cap.clone(), int(stride))));
            let make = fb.let_(Ty::I64, call(alloc, vec![size]), |fb, v| {
                fb.seqs(vec![store(v.clone(), int(0)), store(add(v.clone(), int(8)), cap.clone())], v)
            });
            let fail = oom(&mut fb, Ty::I64);
            let body = if_(le(cap, int(MAX_REQUEST / stride)), make, fail, Ty::I64);
            fb.finish(&name, Ty::I64, body)
        })
    }

    /// `vec.with_capacity(n)`.
    pub(crate) fn vec_with_capacity(&mut self, types: &[TypeDef], elem: Ty) -> FuncId {
        let stride = vec_stride(types, elem);
        let name = format!("Vec.with_capacity.{stride}");
        self.memo(&name.clone(), |t, _| {
            let alloc = t.vec_alloc(stride);
            let fb = Fb::new(&[Ty::I64]);
            let n = fb.p(0);
            let body = if_(lt(int(0), n.clone()), call(alloc, vec![n]), int(EMPTY_STR), Ty::I64);
            fb.finish(&name, Ty::I64, body)
        })
    }

    /// `Vec.grow.S(v) -> Vec`: `v` with room for twice as many elements, in its block if that
    /// can be made longer, or in a new one.
    fn vec_grow(&mut self, stride: i64) -> FuncId {
        let name = format!("Vec.grow.{stride}");
        self.memo(&name.clone(), |t, _| {
            let (alloc, copy, drop) = (t.vec_alloc(stride), t.copy(), t.str_drop());
            let mut fb = Fb::new(&[Ty::I64]);
            let v = fb.p(0);
            let cap = max(&mut fb, int(FIRST_CAP), mul(load(add(v.clone(), int(8))), int(2)));
            let body = fb.let_(Ty::I64, cap, |fb, cap| {
                let size = block_size(fb, add(int(ELEMS), mul(cap.clone(), int(stride))));
                fb.let_(Ty::I64, size, |fb, size| {
                    let moved = fb.let_(Ty::I64, call(alloc, vec![cap.clone()]), |fb, new| {
                        fb.let_(Ty::I64, load(v.clone()), |fb, len| {
                            let from = add(v.clone(), int(ELEMS));
                            let to = add(new.clone(), int(ELEMS));
                            let copied = call(copy, vec![to, from, at(v.clone(), len.clone(), stride)]);
                            fb.seqs(vec![store(new.clone(), len), copied, call(drop, vec![v.clone()])], new)
                        })
                    });
                    t.extended(fb, v, size, cap, moved)
                })
            });
            fb.finish(&name, Ty::I64, body)
        })
    }

    /// `vec.push(v, x)`.
    pub(crate) fn vec_push(&mut self, types: &[TypeDef], elem: Ty) -> FuncId {
        let name = format!("Vec.push({elem:?})");
        let stride = vec_stride(types, elem);
        self.memo(&name.clone(), |t, _| {
            let grow = t.vec_grow(stride);
            let mut fb = Fb::new(&[Ty::I64, elem]);
            let (v, x) = (fb.p(0), fb.p(1));
            let body = fb.let_(Ty::I64, load(v.clone()), |fb, len| {
                let room = lt(len.clone(), load(add(v.clone(), int(8))));
                let v = if_(room, v.clone(), call(grow, vec![v]), Ty::I64);
                fb.let_(Ty::I64, v, |fb, v| {
                    let put = t.store_val(types, elem, at(v.clone(), len.clone(), stride), x);
                    fb.seqs(vec![put, store(v.clone(), add(len, int(1)))], v)
                })
            });
            fb.finish(&name, Ty::I64, body)
        })
    }

    /// `vec.at(v, i)`: the element is loaded; `v` and `i` are expressions without effects.
    pub(crate) fn vec_load(&mut self, types: &[TypeDef], elem: Ty, v: Expr, i: Expr) -> Expr {
        self.load_val(types, elem, at(v, i, vec_stride(types, elem)))
    }

    /// Stores `x` as element `i` of `v`; all are expressions without effects.
    pub(crate) fn vec_store(&mut self, types: &[TypeDef], elem: Ty, v: Expr, i: Expr, x: Expr) -> Expr {
        self.store_val(types, elem, at(v, i, vec_stride(types, elem)), x)
    }

    /// Exchanges the elements `i` and `j` of `v`.
    pub(crate) fn vec_exchange(&mut self, types: &[TypeDef], elem: Ty) -> FuncId {
        let stride = vec_stride(types, elem);
        let name = format!("Vec.exchange.{stride}");
        self.memo(&name.clone(), |t, _| {
            let words = stride / 8;
            let long = (words > UNROLLED).then(|| t.exchange_words());
            let mut fb = Fb::new(&[Ty::I64, Ty::I64, Ty::I64]);
            let (v, i, j) = (fb.p(0), fb.p(1), fb.p(2));
            let body = fb.let_(Ty::I64, at(v.clone(), i, stride), |fb, a| {
                fb.let_(Ty::I64, at(v.clone(), j, stride), |fb, b| {
                    if let Some(f) = long {
                        let all = call(f, vec![a.clone(), b, add(a, int(stride))]);
                        return fb.seq(all, v);
                    }
                    let each = (0..words).map(|k| exchange_word(fb, add(a.clone(), int(8 * k)), add(b.clone(), int(8 * k)))).collect();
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
            let one = exchange_word(&mut fb, a.clone(), b.clone());
            let next = call(me, vec![add(a.clone(), int(8)), add(b, int(8)), end.clone()]);
            let step = fb.seq(one, next);
            let body = if_(lt(a, end), step, Expr::Unit, Ty::Unit);
            fb.finish("rt.exchange", Ty::Unit, body)
        })
    }
}

/// Exchanges the words at `a` and `b`, which may be the same.
fn exchange_word(fb: &mut Fb, a: Expr, b: Expr) -> Expr {
    fb.let_(Ty::I64, load(a.clone()), |fb, x| {
        fb.let_(Ty::I64, load(b.clone()), |fb, y| fb.seq(store(a, y), store(b, x)))
    })
}
