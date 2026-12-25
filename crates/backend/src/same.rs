//! Functions that are the same except for their names are one: a generic function that is used at
//! two types whose values look alike in memory comes out as two copies of the same code.
//!
//! This has to come before `range/calls.rs`, which notes what the callers of each function give it.
//! It comes after `thin.rs`, which takes the results from calls of functions that never return: so the types of equal ones are the same.

use crate::mir::{Block, Fun, Inst, Term};
use std::collections::hash_map::{DefaultHasher, Entry};
use std::collections::HashMap;
use std::hash::{Hash, Hasher};

/// Leaves one of each set of equal functions, and has the others' callers call that. `roots`, which
/// are called from outside, stay.
pub(crate) fn merge(funs: &mut [Option<Fun>], roots: &[u32]) {
    let mut to: Vec<u32> = (0..funs.len() as u32).collect();
    let rest = (0..funs.len() as u32).filter(|i| !roots.contains(i));
    let all: Vec<u32> = roots.iter().copied().chain(rest).collect();
    loop {
        // Calls of a function to itself count as equal; circles of several functions are left alone.
        let mut known: HashMap<u64, u32> = HashMap::new();
        let mut found = false;
        for &i in &all {
            let Some(f) = &funs[i as usize] else { continue };
            match known.entry(hash(f, i)) {
                Entry::Vacant(e) => {
                    e.insert(i);
                }
                Entry::Occupied(e) => {
                    let one = *e.get();
                    if !roots.contains(&i) && funs[one as usize].as_ref().is_some_and(|g| equal(f, i, g, one)) {
                        funs[i as usize] = None;
                        to[i as usize] = one;
                        found = true;
                    }
                }
            }
        }
        if !found {
            break;
        }
        for f in funs.iter_mut().flatten() {
            f.blocks.iter_mut().for_each(|b| calls(b, |g| *g = to[*g as usize]));
        }
    }
}

fn calls(b: &mut Block, mut g: impl FnMut(&mut u32)) {
    b.insts.iter_mut().for_each(|i| {
        if let Inst::Call { func, .. } = i {
            g(func);
        }
    });
    if let Term::Tail { func, .. } = &mut b.term {
        g(func);
    }
}

/// `i` is the function's own number.
fn hash(f: &Fun, i: u32) -> u64 {
    let mut h = DefaultHasher::new();
    (f.nv, &f.params, f.blocks.len()).hash(&mut h);
    for b in &f.blocks {
        (&b.params, b.insts.len()).hash(&mut h);
        for x in &b.insts {
            match x {
                Inst::Call { func, args, rets } => ((*func != i).then_some(func), args, rets).hash(&mut h),
                x => x.hash(&mut h),
            }
        }
    }
    h.finish()
}

fn equal(f: &Fun, i: u32, g: &Fun, j: u32) -> bool {
    // The functions may be large, but this is asked only where the hashes are equal.
    let plain = |f: &Fun, own: u32| {
        let mut blocks = f.blocks.clone();
        blocks.iter_mut().for_each(|b| calls(b, |g| *g = if *g == own { u32::MAX } else { *g }));
        blocks
    };
    f.params == g.params
        && f.nv == g.nv
        && f.narrow == g.narrow
        && (0..f.nv).all(|v| f.class(v) == g.class(v))
        && plain(f, i)
            .iter()
            .zip(&plain(g, j))
            .all(|(a, b)| (&a.params, &a.insts, &a.term, a.rare) == (&b.params, &b.insts, &b.term, b.rare))
        && f.blocks.len() == g.blocks.len()
}
