//! Packages (LANGUAGE.md 4.3): the manifest and lock files, resolution, hashing and the
//! cache of fetched git packages.

pub mod commit;
#[cfg(not(target_arch = "wasm32"))]
pub mod git;
pub mod graph;
pub mod manifest;
pub mod tree;
