//! Which Wasm local holds each value.
//!
//! Two values may share a local if they have the same type and are never live at the same
//! time. The places where a value is live are intervals of positions in the code, laid out
//! block after block; each value takes a local that is free in all of its intervals. The two
//! sides of a move to a block parameter are tried in one local first, since the move is then
//! no code at all.
//!
//! Engines compile locals to registers whatever their number; this is for the size of the
//! code, and for engines' first compilers, which go by locals.

use super::stack::Ins;
use super::Vt;
use crate::mir::{Cfg, NONE};

/// Half open: from the first position where the value is there to the last use.
type Span = (u32, u32);

/// The most locals tried for one value before it gets a new one.
const MAX_TRIED: usize = 64;

/// The largest function that debug builds check afterwards, in blocks times locals.
const MAX_CHECKED: usize = 1 << 22;

pub(super) struct Locals {
    /// The local of each value, `NONE` for values that need none.
    pub(super) of: Vec<u32>,
    /// The number of locals and their type, in order, behind the parameters.
    pub(super) groups: Vec<(u32, Vt)>,
    /// All locals, parameters included.
    pub(super) count: usize,
}

struct Local {
    ty: Vt,
    /// When it is taken, in order.
    busy: Vec<Span>,
    /// How often the code names it.
    weight: u32,
    fixed: bool,
}

/// `params` are the values that come in locals 0, 1 and so on; `ty` is the type of each
/// value. With `alone` no other value gets the local of a parameter.
pub(super) fn assign(cfg: &Cfg, code: &[Vec<Ins>], params: &[u32], ty: &[Vt], alone: bool) -> Locals {
    let n = code.len();
    // Positions of each block, and one more so that empty blocks have some too.
    let mut start = vec![0u32; n];
    let mut end = vec![0u32; n];
    let mut at = 1;
    for &b in &cfg.rpo {
        start[b as usize] = at;
        at += code[b as usize].len() as u32 + 1;
        end[b as usize] = at;
    }
    // Every mention of a value: (value, position, whether it is set there, block).
    let mut mentions: Vec<(u32, u32, bool, u32)> = Vec::new();
    // Pairs of values worth one local.
    let mut pairs: Vec<(u32, u32)> = Vec::new();
    // Of each move that copies a local, where that is read and where the other is set.
    let mut moves: Vec<(u32, Span)> = Vec::new();
    let mut read: Vec<u32> = Vec::new();
    for &b in &cfg.rpo {
        for (k, i) in code[b as usize].iter().enumerate() {
            let p = start[b as usize] + k as u32;
            match *i {
                Ins::Get(v) | Ins::Save(v) => mentions.push((v, p, false, b)),
                Ins::Set(v) | Ins::Tee(v) | Ins::Restored(v) => mentions.push((v, p, true, b)),
                Ins::MoveGet { from, to } => {
                    mentions.push((from, p, false, b));
                    pairs.push((from, to));
                    read.push(p);
                }
                Ins::MoveSet { to, .. } => {
                    mentions.push((to, p, true, b));
                    // The last one read is on top of the stack.
                    moves.push((to, (read.pop().expect("read before"), p)));
                }
                _ => {}
            }
        }
    }
    mentions.sort_unstable();
    let nv = ty.len();
    let mut first = vec![0u32; nv + 1];
    mentions.iter().for_each(|m| first[m.0 as usize + 1] += 1);
    for v in 0..nv {
        first[v + 1] += first[v];
    }
    let mut spans = spans(cfg, &mentions, &first, params, &start, &end);
    // If both sides have the same local, there is no code for the move, and the value stays in
    // the local while the operands of the other moves are computed.
    for (to, span) in moves {
        reserve(&mut spans[to as usize], span);
    }
    let mut hints: Vec<Vec<u32>> = vec![Vec::new(); nv];
    for (a, b) in pairs {
        hints[a as usize].push(b);
        hints[b as usize].push(a);
    }

    let mut of = vec![NONE; nv];
    let mut locals: Vec<Local> = Vec::new();
    let weight = |v: u32| first[v as usize + 1] - first[v as usize];
    for &p in params {
        of[p as usize] = locals.len() as u32;
        let busy = if alone { vec![(0, at)] } else { spans[p as usize].clone() };
        locals.push(Local { ty: ty[p as usize], busy, weight: weight(p), fixed: true });
    }
    let mut order: Vec<u32> = (0..nv as u32).filter(|v| of[*v as usize] == NONE && !spans[*v as usize].is_empty()).collect();
    order.sort_by_key(|v| (spans[*v as usize][0].0, *v));
    for v in order {
        let need = &spans[v as usize];
        let fits = |l: &Local| l.ty == ty[v as usize] && apart(&l.busy, need);
        let hinted = hints[v as usize].iter().map(|w| of[*w as usize]).find(|l| *l != NONE && fits(&locals[*l as usize]));
        let found = hinted.or_else(|| {
            // The locals made last are the ones that were free last.
            let from = locals.len().saturating_sub(MAX_TRIED);
            locals[from..].iter().position(fits).map(|i| (from + i) as u32)
        });
        let l = found.unwrap_or_else(|| {
            locals.push(Local { ty: ty[v as usize], busy: Vec::new(), weight: 0, fixed: false });
            locals.len() as u32 - 1
        });
        of[v as usize] = l;
        let local = &mut locals[l as usize];
        local.weight += weight(v);
        for s in need {
            let i = local.busy.partition_point(|b| b.0 < s.0);
            local.busy.insert(i, *s);
        }
    }
    let locals = number(of, locals, params.len());
    if cfg!(debug_assertions) && n * locals.count <= MAX_CHECKED {
        verify(cfg, code, params, &locals.of, locals.count);
    }
    locals
}

/// Follows each path through the code and panics where a value is read from a local that may
/// hold another one.
fn verify(cfg: &Cfg, code: &[Vec<Ins>], params: &[u32], of: &[u32], count: usize) {
    let mut entry = vec![NONE; count];
    params.iter().for_each(|p| entry[of[*p as usize] as usize] = *p);
    let run = |b: u32, mut held: Vec<u32>, check: bool| {
        let at = |v: u32| of[v as usize] as usize;
        for (k, i) in code[b as usize].iter().enumerate() {
            let needs = match *i {
                Ins::Get(v) | Ins::Save(v) => Some(v),
                // Read when the move is made, if it is no code.
                Ins::MoveGet { from, to } => (at(from) != at(to)).then_some(from),
                Ins::MoveSet { from, to } => (at(from) == at(to)).then_some(from),
                _ => None,
            };
            if let Some(v) = needs.filter(|_| check) {
                assert!(held[at(v)] == v, "{i:?}, instruction {k} of block {b}: local {} may hold {} instead of {v}", at(v), held[at(v)]);
            }
            match *i {
                Ins::Set(v) | Ins::Tee(v) | Ins::Restored(v) | Ins::MoveSet { to: v, .. } => held[at(v)] = v,
                Ins::Restore => {
                    for i in code.iter().flatten() {
                        if let Ins::Save(v) = i {
                            held[at(*v)] = NONE;
                        }
                    }
                }
                _ => {}
            }
        }
        held
    };
    // The value in each local at the end of each block, `NONE` if it depends on the path.
    let mut after: Vec<Option<Vec<u32>>> = vec![None; code.len()];
    let before = |b: u32, after: &[Option<Vec<u32>>]| {
        let from = cfg.preds[b as usize].iter().filter_map(|p| after[*p as usize].clone());
        from.chain((b == cfg.rpo[0]).then(|| entry.clone())).reduce(|mut a, b| {
            a.iter_mut().zip(b).filter(|(a, b)| **a != *b).for_each(|(a, _)| *a = NONE);
            a
        })
    };
    let mut changed = true;
    while std::mem::take(&mut changed) {
        for &b in &cfg.rpo {
            let new = run(b, before(b, &after).expect("a block before it is done"), false);
            changed |= after[b as usize].as_ref() != Some(&new);
            after[b as usize] = Some(new);
        }
    }
    for &b in &cfg.rpo {
        run(b, before(b, &after).expect("all are done"), true);
    }
}

/// Orders the locals by type, the ones the code names most first: indices below 128 take one
/// byte.
fn number(mut of: Vec<u32>, locals: Vec<Local>, params: usize) -> Locals {
    let total = |ty: Vt| locals.iter().filter(|l| !l.fixed && l.ty == ty).map(|l| l.weight).sum::<u32>();
    let mut types = Vt::ALL;
    types.sort_by_key(|t| std::cmp::Reverse(total(*t)));
    let mut new = vec![0u32; locals.len()];
    (0..params).for_each(|i| new[i] = i as u32);
    let mut next = params as u32;
    let mut groups = Vec::new();
    for t in types {
        let mut group: Vec<usize> = (params..locals.len()).filter(|i| locals[*i].ty == t).collect();
        group.sort_by_key(|i| (std::cmp::Reverse(locals[*i].weight), *i));
        for &i in &group {
            new[i] = next;
            next += 1;
        }
        if !group.is_empty() {
            groups.push((group.len() as u32, t));
        }
    }
    of.iter_mut().filter(|l| **l != NONE).for_each(|l| *l = new[*l as usize]);
    Locals { of, groups, count: locals.len() }
}

/// Adds an interval to those of a value.
fn reserve(spans: &mut Vec<Span>, new: Span) {
    let i = spans.partition_point(|s| s.1 < new.0);
    let j = spans.partition_point(|s| s.0 <= new.1);
    let whole = spans[i..j].iter().fold(new, |a, s| (a.0.min(s.0), a.1.max(s.1)));
    spans.splice(i..j, [whole]);
}

/// Whether no interval of one overlaps one of the other. Both are in order.
fn apart(busy: &[Span], need: &[Span]) -> bool {
    let mut i = need.first().map_or(0, |s| busy.partition_point(|b| b.1 <= s.0));
    for s in need {
        while i < busy.len() && busy[i].1 <= s.0 {
            i += 1;
        }
        if i < busy.len() && busy[i].0 < s.1 {
            return false;
        }
    }
    true
}

/// The intervals in which each value is live, in order and none of them empty.
fn spans(cfg: &Cfg, mentions: &[(u32, u32, bool, u32)], first: &[u32], params: &[u32], start: &[u32], end: &[u32]) -> Vec<Vec<Span>> {
    let nv = first.len() - 1;
    let n = start.len();
    let mut is_param = vec![false; nv];
    params.iter().for_each(|p| is_param[*p as usize] = true);
    // For the value at hand: which blocks set it, and at whose start and end it is live.
    let (mut sets, mut live_in, mut live_out) = (vec![NONE; n], vec![NONE; n], vec![NONE; n]);
    let mut out = Vec::with_capacity(nv);
    let mut blocks: Vec<u32> = Vec::new();
    let mut work: Vec<u32> = Vec::new();
    for v in 0..nv as u32 {
        let own = &mentions[first[v as usize] as usize..first[v as usize + 1] as usize];
        if own.is_empty() {
            // A parameter nothing uses still comes in its local.
            out.push(if is_param[v as usize] { vec![(0, 1)] } else { vec![] });
            continue;
        }
        blocks.clear();
        own.iter().filter(|m| m.2).for_each(|m| sets[m.3 as usize] = v);
        let mut last = NONE;
        for m in own {
            if m.3 != last {
                last = m.3;
                blocks.push(last);
                if !m.2 {
                    live_in[last as usize] = v;
                    work.push(last);
                }
            }
        }
        while let Some(b) = work.pop() {
            for &p in &cfg.preds[b as usize] {
                if live_out[p as usize] == v {
                    continue;
                }
                live_out[p as usize] = v;
                if sets[p as usize] != v && live_in[p as usize] != v {
                    live_in[p as usize] = v;
                    blocks.push(p);
                    work.push(p);
                }
            }
        }
        blocks.sort_unstable_by_key(|b| start[*b as usize]);
        let mut spans: Vec<Span> = Vec::new();
        let mut add = |s: Span| match spans.last_mut() {
            Some(l) if l.1 >= s.0 => l.1 = l.1.max(s.1),
            // A value that the first instruction of a block reads needs its local only until
            // then. In order means that both the starts and the ends are, see `apart`.
            _ if s.0 == s.1 => {}
            _ => spans.push(s),
        };
        if is_param[v as usize] {
            // From the start of the function; the entry is the first block.
            add((0, 1));
        }
        let mut i = 0;
        for &b in &blocks {
            let mut from = (live_in[b as usize] == v).then_some(start[b as usize]);
            while i < own.len() && own[i].3 == b {
                let (_, p, set, _) = own[i];
                if set {
                    // Taken even if nothing reads it. A set in the middle of an interval starts
                    // a new one, which joins the last if that is still read here.
                    add((p, p + 1));
                    from = Some(p);
                } else {
                    let s = from.expect("a use has a definition before it");
                    add((s, p));
                }
                i += 1;
            }
            if live_out[b as usize] == v {
                add((from.unwrap_or(start[b as usize]), end[b as usize]));
            }
        }
        out.push(spans);
    }
    out
}
