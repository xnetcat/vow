#!/bin/sh
# Fails when a source file is not laid out as rustfmt would. CI does not call this yet: the
# code has no agreed rustfmt style. When it has one, uncomment the line that runs this in
# .github/workflows/ci.yml.
set -eu
cd "$(dirname "$0")/.."
exec cargo fmt --all --check
