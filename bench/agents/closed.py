#!/usr/bin/env python3
"""Runs a command that can neither read nor list some directories, nor list the ones above them; the kernel sees to it (Landlock, Linux 5.13).

    python3 bench/agents/closed.py DIR[:DIR..] COMMAND ARG..

The agents that are measured are not to find the sources of Vow which may lie on the same machine. Needs no rights. Where the kernel does not have it,
the command runs as it is, and a line on standard error says so."""

import ctypes
import os
import struct
import sys

READ_FILE, READ_DIR = 1 << 2, 1 << 3  # LANDLOCK_ACCESS_FS_READ_FILE and _READ_DIR


def allowed(top, hidden):
    """What lies under `top`, without the hidden directories: whole directories where that is possible."""
    if top in hidden:
        return
    if not any(h.startswith(top.rstrip("/") + "/") for h in hidden):
        yield top
        return
    for name in sorted(os.listdir(top)):
        if not os.path.islink(path := os.path.join(top, name)):
            yield from allowed(path, hidden)


def close(hidden):
    libc = ctypes.CDLL(None, use_errno=True)
    # landlock_create_ruleset, landlock_add_rule and landlock_restrict_self have the same numbers on x86-64 and arm64.
    rules = libc.syscall(444, struct.pack("Q", READ_FILE | READ_DIR), ctypes.c_size_t(8), 0)
    if rules < 0:
        return False
    for path in allowed("/", hidden):
        try:
            fd = os.open(path, os.O_PATH | os.O_CLOEXEC)
        except OSError:
            continue
        rights = READ_FILE | READ_DIR if os.path.isdir(path) else READ_FILE
        libc.syscall(445, rules, 1, struct.pack("=Qi", rights, fd), 0)
        os.close(fd)
    # PR_SET_NO_NEW_PRIVS is asked for before a process may restrict itself.
    return libc.prctl(38, ctypes.c_ulong(1), ctypes.c_ulong(0), ctypes.c_ulong(0), ctypes.c_ulong(0)) == 0 and libc.syscall(446, rules, 0) == 0


def main():
    if len(sys.argv) < 3:
        sys.exit("usage: closed.py DIR[:DIR..] COMMAND ARG..")
    hidden = [os.path.realpath(d) for d in sys.argv[1].split(":")]
    if not sys.platform.startswith("linux") or not close(hidden):
        print("closed.py: this system has no Landlock; the command can see everything", file=sys.stderr)
    os.execvp(sys.argv[2], sys.argv[2:])


if __name__ == "__main__":
    main()
