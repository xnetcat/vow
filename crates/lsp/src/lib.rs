//! The language server of Vow (`vow lsp`), and the same facts for agents without an editor
//! (`vow query`).
//!
//! The command-line driver calls into this crate and gives it, as a [`host::Host`], what only the
//! driver has: the library's files, the loader and the formatter.

pub mod complete;
pub mod disk;
pub mod edits;
pub mod engine;
pub mod found;
pub mod hints;
pub mod host;
pub mod json;
pub mod lens;
pub mod lint;
pub mod names;
pub mod outline;
pub mod paint;
pub mod program;
pub mod query;
pub mod reach;
pub mod rename;
pub mod rpc;
mod said;
pub mod server;
pub mod session;
pub mod text;
