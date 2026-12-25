#!/bin/sh
# ci/capped.sh GIB COMMAND ARG..: runs the command with low priority and, on Linux with systemd, in a memory group
# of its own. If it needs more than GIB, the kernel stops a process of that group only (status 137) and not the
# session that started it. All groups together get 30 GiB, or three quarters of the machine if that is less.
set -eu
[ $# -ge 2 ] || { echo "usage: ci/capped.sh GIB COMMAND ARG.." >&2; exit 2; }
gib=$1; shift
# Without debug information a build directory has a third of the size.
export CARGO_PROFILE_DEV_DEBUG="${CARGO_PROFILE_DEV_DEBUG:-0}"
if command -v systemd-run >/dev/null 2>&1 && systemctl --user show-environment >/dev/null 2>&1; then
  all=$(awk '/^MemTotal/ { g = int($2 / 1048576 * 3 / 4); print (g > 30 ? 30 : g) }' /proc/meminfo)
  systemctl --user set-property --runtime vow-work.slice "MemoryMax=${all}G"
  exec systemd-run --user --scope -q --slice=vow-work.slice -p "MemoryMax=${gib}G" -p MemorySwapMax=0 \
    -p OOMPolicy=continue -- nice -n 10 "$@"
fi
exec nice -n 10 "$@"
