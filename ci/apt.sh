#!/bin/sh
# Installs packages on a runner with Ubuntu: `ci/apt.sh jq gawk`.
#
# A mirror that takes the connection and then says nothing once held a job until its time was over. So the lists and the
# packages have a limited time, and are asked for again. What is there is installed without a limit: half of an
# installation would be worse than a slow one. Packages that are only recommended stay out: with `weston` came speech
# recognition, 27 MB, which was too much for a slow mirror.
#
# Asking the same mirror three times did not help when it was the mirror. GitHub's runners have a list of them, of which the
# first is asked as long as it takes a connection. After an attempt in vain it is taken off the list, unless it is the last.
set -eu

[ $# -gt 0 ] || { echo "usage: $0 PACKAGE.." >&2; exit 2; }
mirrors="${APT_MIRRORS:-/etc/apt/apt-mirrors.txt}"

# `timeout` runs as root like what it ends: a user may not end a process of root.
for _ in 1 2 3; do
  if sudo timeout -k 10 "${APT_SECONDS:-180}" apt-get -o Acquire::Retries=2 update &&
    sudo timeout -k 10 "${APT_SECONDS:-180}" apt-get -o Acquire::Retries=2 install -y --no-install-recommends --download-only "$@"; then
    exec sudo apt-get install -y --no-install-recommends "$@"
  fi
  echo "ci/apt.sh: the mirror did not answer in time" >&2
  if [ -f "$mirrors" ] && [ "$(grep -c '://' "$mirrors")" -gt 1 ]; then
    echo "ci/apt.sh: without $(grep -m 1 '://' "$mirrors")" >&2
    sudo sed -i '0,/:\/\//{/:\/\//d}' "$mirrors"
  fi
done
echo "ci/apt.sh: no packages after three attempts" >&2
exit 1
