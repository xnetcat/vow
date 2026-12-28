"""Damaged and hostile inputs for the readers of the library: `python3 ci/data_test.py damaged PROGRAM` with crates/cli/tests/std/peer/damaged.vow, built.

A damaged text gives a value or an error, the same as Python where Python has a reader. A long one takes time and memory that are a small multiple of its
length. TIMES=20 in the environment makes 20 times as many damaged ones, SHOW=1 prints what each long one took."""
import io
import json
import os
import re
import struct
import subprocess
import sys


def damaged(rnd, b, signs, others):
    """`b` with one to four changes: a byte, a sign of the language, a part left out, doubled or replaced by one of another text, or the end cut off."""
    b = bytearray(b)
    for _ in range(rnd.choice([1, 1, 1, 2, 3, 4])):
        i = rnd.randrange(len(b) + 1)
        j = min(len(b), i + rnd.choice([1, 2, 4, 20]))
        kind = rnd.randrange(9)
        if kind == 0 and b:
            b[i % len(b)] = rnd.randrange(256)
        elif kind == 1 and b:
            b[i % len(b)] ^= 1 << rnd.randrange(8)
        elif kind == 2:
            del b[i:j]
        elif kind == 3:
            b[i:i] = b[i:j]
        elif kind == 4:
            other = rnd.choice(others)
            k = rnd.randrange(len(other) + 1)
            b[i:j] = other[k:k + rnd.choice([1, 4, 30])]
        elif kind == 5 and rnd.random() < 0.3:
            del b[i:]
        else:
            b[i:j if kind == 6 else i] = rnd.choice(signs)
    return bytes(b)


def json_read(b):
    """What Python reads as JSON, less what std/json.vow says that it refuses: (value,), or None."""
    def finite(s):
        if abs(float(s)) == float("inf"):
            raise ValueError
        return float(s)

    def whole(s):
        return int(s) if len(s) < 25 and -2**63 <= int(s) < 2**63 else finite(s)

    def refuse(_):
        raise ValueError

    def depth(v):
        if isinstance(v, str):
            # Half of a surrogate pair is an error.
            v.encode()
        if isinstance(v, dict):
            return 1 + max([0, *map(depth, v), *map(depth, v.values())])
        return 1 + max([0, *map(depth, v)]) if isinstance(v, list) else 0
    try:
        v = json.loads(b.decode(), parse_int=whole, parse_float=finite, parse_constant=refuse)
        return (v,) if depth(v) <= 256 else None
    except (ValueError, RecursionError):
        return None


def toml_read(b):
    """The same for TOML, as a text in which the order of the names does not count. (NaN is not the same as itself.)"""
    import tomllib

    def number(s):
        # What is too large is an error in std/toml.vow, and infinite in Python.
        if abs(float(s)) == float("inf") and "inf" not in s:
            raise ValueError
        return float(s)

    def shown(v):
        if isinstance(v, dict):
            return "{" + ",".join(f"{k!r}:{shown(v[k])}" for k in sorted(v)) + "}"
        return "[" + ",".join(map(shown, v)) + "]" if isinstance(v, list) else repr(v)
    try:
        return shown(tomllib.loads(b.decode(), parse_float=number))
    except (ValueError, RecursionError):
        return None


# What TOML 1.1 has more than 1.0: a time without seconds, `\e` and `\x41`, and `{ .. }` in several lines or with a comma at its end.
# There may be up to two more pairs of braces in the braces.
TOML_11 = re.compile(rb"(?<![\d:+-])\d\d:\d\d(?!:\d\d)|\\[ex]|\{(?:[^{}]|\{(?:[^{}]|\{[^{}]*\})*\})*[\n#]|,[ \t\r\n]*\}")


def toml_11(b):
    """Whether std/toml.vow, which reads TOML 1.1, may be right to read a text that Python refuses. Python reads 1.1 from 3.15 on."""
    return sys.version_info < (3, 15) and TOML_11.search(b) is not None


def words(s, *more):
    return [x.encode("utf-8", "surrogatepass") for x in s.split(" ")] + [b"\xff", b"\x00", b" ", b"\n", *more]


SIGNS = {
    "json": words(r'[ ] { } , : " \ \u \ud800 \udc00 0 - . e E+ 1e999 -0 0. 123456789012345678901 null true nul /**/ [[ ]] \n é NaN', b"\r", b"\t", b"\xed\xa0\x80", b"\xef\xbb\xbf"),
    "toml": words("""[ ] [[ ]] { } , = . " ' \""" ''' \\ # 0x 0o 0b _ + - e inf nan true T Z : 24:00:00 1979-02-30 a é""", b"\r", b"\r\n", b"\t"),
    "yaml": words(r"""- : ? & * ! | > ' " [ ] { } , # % @ ` --- ... <<: \ \x &a *a !!str !<a> |2-""", b"\r", b"\t", b"\n  ", b": "),
    "proto": words('{ } ; = 1 message enum oneof map< > " /* // reserved to max . - 0x rpc'),
    "zone": [b"\0", b"\xff", b"\n", b",", b"M3.5.0", b"<", b">", b"/25", b"-", b"\0\0\0\0"],
}
TOML = [
    b"a = 1\n", b"b.c = 'x'\n", b'[t]\nx = [1, 2.5, "\\u00e4\\n"]\n', b"[[l]]\nn = {a = 1, b.c = true}\n", b"[[l]]\n[l.m]\nz = 1979-05-27T07:32:00.5Z\n",
    b"d = 1979-05-27\nt = 07:32:00\n", b's = """a\n  \\\n  b"""\n', b"r = '''c\\d'''\n", b"h = 0xDEAD_beef\no = 0o17\nz = 0b101\n", b"f = -1.5e-3\ni = -inf\n",
    b'"q r"."" = [[], [{}], ""] # end\n', b'[t.u."v w"]\nk = +9_223\n', b"e = 1979-05-27 07:32:00-07:00\n"]
YAML = [
    b"a: 1\n", b"- x\n- [1, {b: c}]\n", b"k: &a {x: 1}\nl: *a\nm:\n  <<: *a\n", b"s: |\n  a\n\n  b\nt: >-\n  c\n  d\n", b'? q\n: "\\x41\\u00e4"\n', b"--- !t\n- 'it''s'\n...\n",
    b"%YAML 1.2\n---\nn: ~\n", b"- - - 1\n  - 2\n", b"a:\n  - b: 0x1f\n    c: .inf\n"]
SCHEMA = b'syntax = "proto3"; message M { repeated M m = 1; repeated int32 n = 2; string s = 3; map<string, M> p = 4; oneof o { M a = 5; string b = 6; } M q = 7; }'


def floods():
    """Texts that are long because a part comes many times: (reader, what it is, the bytes, the second text)."""
    out = []

    def add(op, *parts, before=b"", after=b"", more=b""):
        for p in parts:
            out.append((op, p, before + p * (100000 // len(p)) + after, more))

    def each(op, what, n, part, before=b"", after=b""):
        out.append((op, what, before + b"".join(part(i) for i in range(n)) + after, b""))
    add("json", b"[", b'{"a":', b"[],", b'"a",', b"1,", b"-", b"\\", b" ", b'"', b"1e", b"{", b"0")
    add("json", b"[],", b'"\\u00e4",', b"1.5e3,", b"[[[]]],", b'{"a":1},', b"12345678901234567890,", b"0.1234567890123456789e-300,", before=b"[", after=b"0]")
    add("json", b"9", b"0", b"\\n", b"\\ud83d\\ude00", before=b'["', after=b'"]')
    add("json", b"9", b"1234567890", b"0", before=b"[0.", after=b"]")
    add("json", b"9", b"1234567890", before=b"[", after=b"]")
    each("json", "names", 20000, lambda i: b'"k%d":%d,' % (i, i), b"{", b'"k":1}')
    add("json", b'"k":1,', before=b"{", after=b'"k":1}')
    add("toml", b"a", b"[a]\n", b"[[a]]\n", b"a.", b"[", b"a=[", b"a={", b"#\n", b"\n", b'"', b"'''", b"a.b=1\n", b"_")
    add("toml", b"[", b"{},", b"1,", b"\n", b"#a\n", b'"\\n",', b"1_0", b"{a=1},", b"a", before=b"a=[", after=b"]")
    add("toml", b".a", b"a", before=b"a", after=b"=1")
    each("toml", "names", 15000, lambda i: b"k%d=1\n" % i)
    each("toml", "tables", 8000, lambda i: b"[a.b%d]\nx=1\n" % i)
    each("toml", "tables around others", 6000, lambda i: b"[a%d.b.c]\n[a%d.b]\n" % (i, i))
    each("toml", "names in names", 10000, lambda i: b"a.b%d.c=1\n" % i, b"[t]\n")
    add("yaml", b"- ", b"a: ", b"[", b"{", b"? ", b"- a\n", b"&a ", b"*a ", b"!t ", b'"', b"'", b"\n", b" ", b"#\n", b"---\n", b"...\n", b"a\n", b"|\n", b"-", b":", b"%a\n", b"<<: ", b", ", b"\t", b"!<a ")
    add("yaml", b"a,", b"{},", b"'a',", b"a: b,", b"&a b,", b"\n", b'"\\n",', b"!a b,", b"a\n", b"#a\n", b"? ", b"&a b,*a,", before=b"[", after=b"]")
    for sign in b"|\n", b">\n":
        add("yaml", b" a\n", b"\n", b" \n", b"  a\n", before=sign, after=b"\n")
    for sign in b'"', b"'":
        add("yaml", b"a ", b"a\n ", b"\n ", b" ", before=sign, after=sign)
    add("yaml", b"a\n ", b" ", b"a ", b"a:", before=b"b")
    each("yaml", "names", 15000, lambda i: b"k%d: 1\n" % i)
    each("yaml", "anchors", 8000, lambda i: b"- &a%d x\n- *a%d\n" % (i, i // 2))
    each("yaml", "steps", 1500, lambda i: b" " * (i % 200) + b"a:\n")
    add("xml", b"<a>", b"<", b"&amp;", b"<!--", b"<?a ", b"<a ", b"]]", b" ", b"&", b"<a/>")
    add("xml", b"<a/>", b"&lt;", b"&#65;", b"<!---->", b"<?a?>", b"x", b"]", b"]]", b"\r", b"<![CDATA[]]>", b"<b>x</b>", b"&", b"<a", b"</a>", before=b"<r>", after=b"</r>")
    add("xml", b"a", b" ", b"&lt;", b"\n", before=b'<r a="', after=b'"/>')
    add("xml", b"a", b"[", b"<!---->", b"<?a?>", b"''", b" ", before=b"<!DOCTYPE r [", after=b"]><r/>")
    each("xml", "attributes", 12000, lambda i: b" k%d=''" % i, b"<r", b"/>")
    for op in "msgpack", "cbor":
        add(op, *[bytes([b]) for b in {*range(0, 256, 32), *range(0xc0, 0xe0), 0x5f, 0x7f, 0x9f, 0xbf, 0xff}], b"\x91", b"\x81", b"\xa1", b"\xbf\x61", b"\x5f\x40", b"\xdd\xff\xff\xff\xff", b"\xdf\x7f\xff\xff\xff", b"\x9b\x7f" + b"\xff" * 7, b"\xc2\x41\x01")
    count = (40000).to_bytes(4, "big")
    add("cbor", b"\x01", before=b"\x9a" + (100000).to_bytes(4, "big"))
    add("cbor", b"\x61a", before=b"\x7f", after=b"\xff")
    each("msgpack", "names", 40000, lambda i: b"\xa5%05d\xc0" % i, b"\xdf" + count)
    each("cbor", "names", 40000, lambda i: b"\x65%05d\xf6" % i, b"\xba" + count)
    add("csv", b",", b'"', b'""', b"\n", b"\r\n", b"a,", b'"a",', b"\r", b'"\n"', b'"\n', b'a"', b"a")
    add("decode", b"\x0a\x00", b"\x12\x01\x01", b"\x10\x01", b"\x1a\x01a", b"\x22\x00", b"\x2a\x00", b"\x32\x01a", b"\x3a\x00", b"\x3a\x02\x10\x01", b"\x0b", b"\x0b\x0c", b"\x80", b"\x48\x01", b"\x0a\x02\x0a\x00", more=SCHEMA)
    for tag in b"\x3a", b"\x0a", b"\x2a":
        b, kept = b"", b""
        while len(b) < 60000:
            size, head = len(b), b""
            while size > 127:
                head, size = head + bytes([size % 128 + 128]), size // 128
            b = tag + head + bytes([size]) + b
            kept = b if len(b) < 250 else kept
        out += [("decode", ("deep", tag), b, SCHEMA), ("decode", ("many that are deep", tag), kept * 400, SCHEMA)]
    add("proto", b"message A{", b"}", b";", b"/*", b"//\n", b'"', b"option a=1;", b"enum E{}", b"message A{}", b"a.", b'import "a";', b" ", b"{", b'syntax="proto3";')
    each("proto", "messages", 4000, lambda i: b"message M%d{M%d a=1;}" % (i, i // 2), b'syntax = "proto3";')
    each("proto", "messages in messages", 60, lambda i: b"message M{", b'syntax = "proto3";', b"M a = 1;" + b"}" * 60)
    each("proto", "fields", 6000, lambda i: b"int32 f%d=%d;" % (i, i + 1), b'syntax = "proto3"; message M{', b"}")
    each("proto", "values", 6000, lambda i: b"F%d=%d;" % (i, i), b'syntax = "proto3"; enum E{', b"}")

    def head(*n):
        return b"TZif2" + bytes(15) + struct.pack(">6I", *n)
    first = head(0, 0, 0, 0, 1, 1) + bytes(7)
    changes = b"".join(struct.pack(">q", i) for i in range(12000))
    out.append(("zone", "changes", first + head(0, 0, 0, 12000, 1, 4) + changes + bytes(12000) + bytes(6) + b"UTC\0\nUTC0\n", b"1 2 3"))
    out.append(("zone", "a count that is not there", first + head(0, 0, 0, 2**32 - 1, 1, 4) + changes, b"1"))
    out.append(("zone", "a long name", first + head(0, 0, 0, 0, 200, 100000) + b"\0\0\0\0\0\1" * 200 + b"a" * 99999 + b"\0\n<" + b"a" * 100000 + b">0\n", b"1 2"))
    return out


def took_on_windows(program, op, a, b):
    """[`took`], where there is neither `ulimit` nor `resource`: the system knows the time of a process until its handle is closed."""
    import ctypes
    from ctypes import wintypes
    run = subprocess.Popen([os.path.abspath(program)], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    try:
        said, _ = run.communicate(f"{op} {a.hex() or '-'} {b.hex() or '-'}\n".encode(), timeout=60)
    except subprocess.TimeoutExpired:
        run.kill()
        run.communicate()
        return 60, False, b"no end"
    born, gone, kernel, user = (wintypes.FILETIME() for _ in range(4))
    if not ctypes.windll.kernel32.GetProcessTimes(wintypes.HANDLE(int(run._handle)), *map(ctypes.byref, (born, gone, kernel, user))):
        raise ctypes.WinError()
    seconds = sum((t.dwHighDateTime << 32) + t.dwLowDateTime for t in (kernel, user)) / 1e7
    good = run.returncode == 0
    return seconds, good, bytes.fromhex(said.decode()) if good else said


def took(program, op, a, b, memory):
    """Seconds of the processor, and the answer or what was said instead of one. `memory`: the kB that it may have; only Linux counts them."""
    if sys.platform == "win32":
        return took_on_windows(program, op, a, b)
    import resource
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    # macOS has the limit, too, but its own library says something about it, and does not count what matters here.
    limits = f"ulimit -t 20; ulimit -d {memory}" if sys.platform == "linux" else "ulimit -t 20"
    run = subprocess.run(["sh", "-c", f'{limits}; exec "$0"', os.path.abspath(program)],
                         input=f"{op} {a.hex() or '-'} {b.hex() or '-'}\n".encode(), stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    good = run.returncode == 0
    said = bytes.fromhex(run.stdout.decode()) if good else run.stdout + run.stderr
    return after.ru_utime + after.ru_stime - before.ru_utime - before.ru_stime, good, said


def long_ones(program):
    """A machine can be busy, so what counts is the time of the processor, and the limits are far from what is used."""
    bad = 0
    for op, what, a, b in floods():
        seconds, good, said = took(program, op, a, b, 32000)
        about = f"{seconds:.2f} s, {op} {what!r}, {len(a)} bytes: {said[:80]}"
        if os.environ.get("SHOW"):
            print(about)
        if not good or seconds > 3:
            bad += 1
            print("too much: " + about)
    if bad:
        sys.exit(f"{bad} long inputs take too much")


def zones(rnd, same, times):
    """Damaged files of time zones: an error, or what Python makes of them."""
    import datetime
    # The one in Python: the one in C crashes at some damaged files.
    from zoneinfo._zoneinfo import ZoneInfo
    files = [open("/usr/share/zoneinfo/" + x, "rb").read() for x in ("Europe/Berlin", "America/New_York", "Asia/Tokyo", "Africa/Casablanca", "UTC")]
    moments = [-3_000_000_000, 0, 500_000_000, 1_700_000_000, 1_720_000_000, 4_000_000_000]
    epoch = datetime.datetime(1970, 1, 1, tzinfo=datetime.timezone.utc)

    class File(io.BytesIO):
        """ZoneInfo waits for ever for the last line of a file that has none."""
        def read(self, n=-1):
            b = super().read(n)
            if n > 0 and not b:
                raise ValueError
            return b

    def read(b):
        """What each moment has: None before the first change, where RFC 9636 takes the first kind and Python the first one that is not summer time."""
        try:
            z = ZoneInfo.from_file(File(b))
            there = [None if t < min(z._trans_utc, default=t) else (epoch + datetime.timedelta(seconds=t)).astimezone(z) for t in moments]
            return [d and f"{int(d.utcoffset().total_seconds())} {d.tzname()}".encode() for d in there]
        except Exception:
            return None
    for _ in range(2000 * times):
        b = damaged(rnd, rnd.choice(files), SIGNS["zone"], files)

        def right(got, want=read(b)):
            got = bytes.fromhex(got)
            if got.startswith(b"error: "):
                return True
            *said, end = got.split(b"\0")
            return end == b"" and len(said) == len(moments) and (want is None or all(w in (None, g) for w, g in zip(want, said)))
        same("zone", b, " ".join(map(str, moments)), right)


def run(rnd, same, program, schemas, zones_fault):
    from yaml_test import value
    times = int(os.environ.get("TIMES", "1"))

    def as_read(read, b, newer=lambda b: False):
        def right(got, want=read(b)):
            got = bytes.fromhex(got)
            if got.startswith(b"error: "):
                return want is None
            return newer(b) if want is None else read(got) == want
        return right

    def ends(got):
        return bytes.fromhex(got).startswith((b"ok", b"error: "))
    texts = [json.dumps(value(rnd, 4), ensure_ascii=rnd.random() < 0.5).encode() for _ in range(300)]
    for _ in range(8000 * times):
        b = damaged(rnd, rnd.choice(texts), SIGNS["json"], texts)
        same("json", b, "", as_read(json_read, b))
        b = damaged(rnd, b"".join(rnd.choice(TOML) for _ in range(rnd.randrange(1, 6))), SIGNS["toml"], TOML)
        same("toml", b, "", as_read(toml_read, b, toml_11))
        b = damaged(rnd, b"".join(rnd.choice(YAML) for _ in range(rnd.randrange(1, 4))), SIGNS["yaml"], YAML)
        same("yaml", b, "", ends)
    for _ in range(300 * times):
        same("proto", damaged(rnd, rnd.choice(schemas), SIGNS["proto"], schemas), "", ends)
    if zones_fault:
        print(f"left out: {zones_fault}")
    else:
        zones(rnd, same, times)
    long_ones(program)
