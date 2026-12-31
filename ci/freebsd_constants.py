#!/usr/bin/env python3
"""Has a C compiler say whether the numbers in `crates/backend/src/x86bsd/` are those of the headers of FreeBSD: the system
calls, constants, sizes and offsets of `system.rt`, and the tables of errors and signals in `x86bsd.rs`.

    python3 ci/freebsd_constants.py SYSROOT ..

A SYSROOT has the `usr/include` of a release (`base.txz` of download.freebsd.org). Standard library only, and clang."""

import errno
import os
import re
import signal
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SOURCE = os.path.join(ROOT, "crates", "backend", "src")

HEADERS = """
#define _ACL_PRIVATE
#include <sys/param.h>
#include <sys/types.h>
#include <sys/acl.h>
#include <sys/cpuset.h>
#include <sys/extattr.h>
#include <sys/fcntl.h>
#include <sys/ioctl.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <sys/signal.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/sysctl.h>
#include <sys/thr.h>
#include <sys/ucontext.h>
#include <sys/umtx.h>
#include <sys/un.h>
#include <sys/wait.h>
#include <machine/sysarch.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <dirent.h>
#include <errno.h>
#include <poll.h>
#include <stddef.h>
#include <stdlib.h>
#include <termios.h>
#include <time.h>
#include <unistd.h>
"""

# Structs that C knows by another name.
TYPES = {"siginfo": "siginfo_t", "ucontext": "ucontext_t", "termios": "struct termios", "sigaltstack": "stack_t"}
FIELDS = {"uc_mcontext_mc_rsp": "uc_mcontext.mc_rsp"}
# What only the newer releases have, with the value of `__FreeBSD_version` from which on.
NEWER = {"AT_RENAME_NOREPLACE": 1500000, "SYS_renameat2": 1500000}
# Errors that Linux has no number of the same name for, and what they are taken for.
ERRORS = {"EPROCLIM": "EAGAIN", "EFTYPE": "EINVAL", "ENOATTR": "ENODATA", "EAUTH": "EACCES", "ENEEDAUTH": "EACCES",
          "ECAPMODE": "EPERM", "ENOTCAPABLE": "EPERM", "EINTEGRITY": "EIO", "EDOOFUS": "EIO", "EBADRPC": "EIO", "ERPCMISMATCH": "EIO",
          "EPROGUNAVAIL": "EIO", "EPROGMISMATCH": "EIO", "EPROCUNAVAIL": "EIO"}


def read(*path):
    with open(os.path.join(SOURCE, *path), encoding="utf-8") as f:
        return f.read()


def c_name(name):
    """What a constant of `system.rt` is in C."""
    if name.startswith("sizeof__"):
        kind = name[len("sizeof__"):]
        return f"sizeof({TYPES.get(kind, 'struct ' + kind)})"
    found = re.fullmatch(r"(_?[a-z]\w*?[a-z\d])__(\w+)", name)
    if found:
        kind, field = found.groups()
        return f"offsetof({TYPES.get(kind, 'struct ' + kind)}, {FIELDS.get(field, field)})"
    return name


def table(source, name):
    body = re.search(rf"const {name}: \[[^\]]*\] =\s*\[(.*?)\];", source, re.S)[1]
    return [int(n) for n in re.sub(r"//.*", "", body).replace(",", " ").split()]


def claims():
    """Pairs of an expression of C and its value."""
    source = read("x86bsd", "system.rt")
    calls = re.search(r"^kernel \{\n(.*?)^\}", source, re.S | re.M)[1]
    for number, name in re.findall(r"^\s*(\d+) (\w+)\(", calls, re.M):
        yield f"SYS_{name}", int(number)
    known = {}
    for name, value in re.findall(r"^const (\w+) = ([^;]+);", source, re.M):
        if name in known:
            sys.exit(f"{name} is there twice")
        known[name] = eval(value, {"__builtins__": {}}, known)  # numbers, names of others and operators
        if not name.startswith(("L_", "OUR_")):
            yield c_name(name), known[name]
    # The numbers that `x86bsd.rs` calls the system with itself.
    for number, name in re.findall(r"RAX, (\d+), false\); // (\w+)", read("x86bsd.rs")):
        yield f"SYS_{name}", int(number)


def wrong_entries(names):
    """What is wrong in the tables, for the numbers of errors and signals that FreeBSD has."""
    source, macos = read("x86bsd.rs"), read("a64mac.rs")
    errors, linux, own = table(source, "ERRORS"), table(macos, "LINUX_SIGNALS"), table(macos, "MAC_SIGNALS")
    for name, number in names.items():
        if name.startswith("SIG"):
            there = getattr(signal, name, None)
            if there is not None and (linux[number] != there or own[there] != number):
                yield f"{name} is {number}, and {there} on Linux"
        elif name != "ELAST":
            there = getattr(errno, ERRORS.get(name, name), None)
            if there is None or errors[number] != there:
                yield f"{name} is {number}, and {there} on Linux"


def main():
    if sys.platform != "linux" or len(sys.argv) < 2:
        sys.exit(__doc__)
    for sysroot in sys.argv[1:]:
        clang = ["clang", "--target=x86_64-unknown-freebsd14", f"--sysroot={sysroot}", "-x", "c", "-", "-w"]
        macros = subprocess.run([*clang, "-dM", "-E"], input=HEADERS, capture_output=True, text=True, check=True).stdout
        numbers = {name: int(n) for name, n in re.findall(r"^#define (\w+) (\d+)$", macros, re.M)}
        version = numbers["__FreeBSD_version"]
        # `errno.h` alone says which are errors: `ECHO` is none.
        errors = subprocess.run([*clang, "-dM", "-E"], input="#include <errno.h>", capture_output=True, text=True, check=True).stdout
        names = {n: numbers[n] for n in re.findall(r"^#define (E[A-Z\d]+) \d+$", errors, re.M)}
        names.update({n: v for n, v in numbers.items() if re.fullmatch(r"SIG[A-Z\d]+", n) and 0 < v < 32})
        sure = [(e, v) for e, v in claims() if version >= NEWER.get(e, 0)]
        lines = [f'_Static_assert((unsigned int)({e}) == {v & 0xFFFFFFFF}u, "{e} is not {v}");' for e, v in sure]
        done = subprocess.run([*clang, "-fsyntax-only", "-ferror-limit=0"], input="\n".join([HEADERS, *lines]), capture_output=True, text=True)
        wrong = list(wrong_entries(names))
        print(done.stderr, end="")
        for w in wrong:
            print(f"a table is wrong: {w}")
        if done.returncode or wrong:
            sys.exit(f"{sysroot} (FreeBSD {version}): not all numbers are right")
        print(f"FreeBSD {version}: {len(sure)} numbers and {len(names)} entries of tables are right")


main()
