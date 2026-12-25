//! A look at what a program does with its heap, for tests of the rules of ownership: with
//! [`Interpreter::watch_heap`](crate::Interpreter::watch_heap) every access has to be inside of a block that is
//! allocated and not freed yet, and only such a block may be freed. Without it a program that uses freed memory
//! reads whatever is there.
//!
//! The allocator is part of the program (`crates/lower/src/rt.rs`). It is known by the names of its functions, and
//! what these do to memory themselves is not looked at.

use std::collections::BTreeMap;

use crate::BackendError;

/// What a function of the allocator does.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Act {
    /// Its result is the address of a new block.
    New,
    /// It gives back the block at its first argument.
    Free,
    /// It makes the block at its first argument longer, if its result is true.
    Extend,
}

impl Act {
    pub(crate) fn of(name: &str) -> Option<Act> {
        match name {
            "rt.free" | "rt.free_small" => Some(Act::Free),
            "rt.extend" => Some(Act::Extend),
            _ if name == "rt.alloc" || name.starts_with("rt.alloc.") || name == "rt.alloc_slow" => Some(Act::New),
            _ => None,
        }
    }
}

#[derive(Default)]
pub(crate) struct Watch {
    /// The end of each live block by its start. A block starts with its header, 8 bytes before its address.
    live: BTreeMap<i64, i64>,
    /// Where the first block started: what is before it belongs to the runtime and to static strings.
    least: Option<i64>,
    /// The allocator is running.
    pub(crate) inside: bool,
}

impl Watch {
    /// The block at the address `p`, whose header is in `memory`, is live now.
    pub(crate) fn add(&mut self, memory: &[u8], p: i64) {
        let start = p.wrapping_sub(8);
        let header = usize::try_from(start).ok().and_then(|s| memory.get(s..s.checked_add(8)?)).and_then(|b| b.try_into().ok());
        // The low bits of a header are flags.
        let size = header.map_or(0, i64::from_le_bytes) & -16;
        self.live.insert(start, start.saturating_add(size));
        self.least = Some(self.least.map_or(start, |l| l.min(start)));
    }

    pub(crate) fn free(&mut self, p: i64) -> Result<(), BackendError> {
        match self.live.remove(&p.wrapping_sub(8)) {
            Some(_) => Ok(()),
            None => Err(BackendError::runtime(format!("the program frees {p}, where no block is live"))),
        }
    }

    pub(crate) fn touch(&self, addr: i64, len: i64) -> Result<(), BackendError> {
        let end = addr.saturating_add(len);
        if self.inside || len == 0 || self.least.is_none_or(|l| end <= l) {
            return Ok(());
        }
        match self.live.range(..=addr).next_back() {
            Some((_, last)) if end <= *last => Ok(()),
            _ => Err(BackendError::runtime(format!("the program touches {len} bytes at {addr}, which are in no live block"))),
        }
    }

    /// How many blocks are live.
    pub(crate) fn count(&self) -> usize {
        self.live.len()
    }
}
