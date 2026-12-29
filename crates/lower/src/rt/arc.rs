//! Handles that are counted (`std/arc.vow`). All handles to a value are the address of one block:
//!
//! | Offset | Content |
//! |---|---|
//! | [`LOCK`] | the lock of the count, in a program with threads |
//! | [`COUNT`] | how many handles there are |
//! | [`VALUE`] .. | the value, as in a vector |
//!
//! The value is written before the first handle is there, and read by whoever has one. It is taken out by the thread that gives back the
//! last handle. That thread took the lock after every other one that had a handle gave it back, so it comes after all that these did.
//! The count is no larger than the number of handles that are in memory, so it does not overflow.

use super::chan::{at, change, field};
use super::*;

const LOCK: i64 = 0;
const COUNT: i64 = 8;
const VALUE: i64 = 16;

impl FnTable {
    /// `steps` for the count of `a`, while no other thread looks at it.
    fn arc_alone(&self, a: &Expr, steps: Expr, fb: &mut Fb) -> Expr {
        if self.threaded {
            fb.seq(prim(PrimOp::Lock, vec![at(a, LOCK)]), steps)
        } else {
            steps
        }
    }

    fn arc_unlock(&self, a: &Expr) -> Expr {
        if self.threaded {
            prim(PrimOp::Unlock, vec![at(a, LOCK)])
        } else {
            Expr::Unit
        }
    }

    /// `arc.new(value)`
    pub(crate) fn arc_new(&mut self, types: &Types, elem: Ty) -> FuncId {
        self.memo(&format!("Arc.new.{elem:?}"), |t, _| {
            let mut fb = Fb::new(&[elem]);
            let value = fb.p(0);
            let block = t.alloc_known(block_of(VALUE + types.bytes(elem)));
            let body = fb.let_(Ty::I64, block, |fb, a| {
                let put = t.store_val(types, elem, at(&a, VALUE), value);
                fb.seqs(vec![store(at(&a, LOCK), int(0)), store(at(&a, COUNT), int(1)), put], a)
            });
            fb.finish(&format!("Arc.new.{elem:?}"), Ty::I64, body)
        })
    }

    /// `arc.clone(a)`
    pub(crate) fn arc_clone(&mut self) -> FuncId {
        self.memo("Arc.clone", |t, _| {
            let mut fb = Fb::new(&[Ty::I64]);
            let a = fb.p(0);
            let more = fb.seqs(vec![change(&a, COUNT, 1), t.arc_unlock(&a)], a.clone());
            let body = t.arc_alone(&a, more, &mut fb);
            fb.finish("Arc.clone", Ty::I64, body)
        })
    }

    /// `arc.at(a)`
    pub(crate) fn arc_load(&mut self, types: &Types, elem: Ty, a: Expr) -> Expr {
        self.load_val(types, elem, at(&a, VALUE))
    }

    /// `arc.release(a)`, of the type `released`.
    pub(crate) fn arc_release(&mut self, types: &Types, elem: Ty, erased: bool, released: TypeId) -> FuncId {
        let free = self.free();
        let name = format!("Arc.release.{}", released.0);
        self.memo(&name.clone(), |t, _| {
            let mut fb = Fb::new(&[Ty::I64]);
            let a = fb.p(0);
            let ty = Ty::Data(released);
            let others = Expr::Ctor { ty: released, ctor: 0, args: vec![] };
            let value = t.arc_load(types, elem, a.clone());
            let last = fb.let_(elem, value, |fb, x| {
                let args = if erased { vec![] } else { vec![x] };
                fb.seq(call(free, vec![a.clone()]), Expr::Ctor { ty: released, ctor: 1, args })
            });
            let count = fb.let_(Ty::I64, sub(field(&a, COUNT), int(1)), |fb, n| {
                let steps = vec![store(at(&a, COUNT), n.clone()), t.arc_unlock(&a)];
                fb.seqs(steps, ne0(n, others, last, ty))
            });
            let body = t.arc_alone(&a, count, &mut fb);
            fb.finish(&name, ty, body)
        })
    }
}
