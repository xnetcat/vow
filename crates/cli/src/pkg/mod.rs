//! Packages (docs/v2/D.md): the manifest and lock files, resolution, hashing and the
//! cache of fetched git packages.

pub mod manifest;
pub mod sha256;
pub mod git;
pub mod graph;
pub mod tree;
