#!/bin/sh
# Fails when a source file is not laid out as rustfmt does it with rustfmt.toml. `cargo fmt --all` mends it.
set -eu
cd "$(dirname "$0")/.."
exec cargo fmt --all --check
