#!/usr/bin/env python3
"""Writes std/zones.vow, the time zones that are in the compiler: python3 ci/zones.py /usr/share/zoneinfo > std/zones.vow

The directory is that of the time zone database (https://www.iana.org/time-zones), as `zic` makes it, with its `tzdata.zi`. The
database is in the public domain. Of each zone only the rule of today is taken, which is at the end of its file, and the day from
which on it says the same as the file, but no day before 1970: zones that agree since then are one in the usual files, and have a past of
their own in others of the same version, as in those of macOS (`PACKRATDATA`).

Old names (`US/Eastern`) and second names stand in a table of their own, by the lines `L` of `tzdata.zi`: many systems have no files for them, Ubuntu
only in the package `tzdata-legacy`. So it does not matter whether the machine that runs this has them.
"""
import bisect
import collections
import multiprocessing
import os
import struct
import sys

HEAD = '''// The rules by which time zones change their clocks today, for `std/zone.vow` where the system has no files of them: version {version} of the
// time zone database (https://www.iana.org/time-zones), which is in the public domain.
// Written by `ci/zones.py`; do not change it by hand.

import "std/option.vow";
import "std/text.vow";

// The last place before `i` where `s` has the byte `b`, or -1.
fn zones.last(ref s: Str, b: i64, i: i64) -> i64 where i <= Str.len(s) decreases i {{
  if 0 < i {{ if s[i - 1] == b {{ i - 1 }} else {{ zones.last(s, b, i - 1) }} }} else {{ -1 }}
}}

// A line for each rule: the rule, and for each day from which on it is right, counted from 1970, `|`, the day and the names of the zones.
fn zones.all() -> Str {{
  "{table}"
}}

// A line for each zone that has other names, too: its name, and behind it the others.
fn zones.links() -> Str {{
  "{links}"
}}

// The zone that `name` is another name of, such as `America/New_York` for `US/Eastern`.
fn zones.link(ref name: Str) -> option.Owned(Str) {{
  let all = zones.links();
  let what = $" {{name}} ";
  let r = match text.find(all, what, 0) {{
    none => option.Owned.none(Str),
    some(at) => if at <= Str.len(all) {{
      let line = zones.last(all, '\\n', at) + 1;
      option.Owned.some(Str, text.slice(all, line, option.or(text.find_byte(all, ' ', line), 0)))
    }} else {{
      option.Owned.none(Str)
    }},
  }};
  let _ = Str.drop(all);
  let _ = Str.drop(what);
  r
}}

// For the name of a zone that is no link the day, a space and the rule.
fn zones.rule(ref name: Str) -> option.Owned(Str) {{
  let all = zones.all();
  let what = $" {{name}} ";
  let r = match text.find(all, what, 0) {{
    none => option.Owned.none(Str),
    some(at) => if at <= Str.len(all) {{
      let line = zones.last(all, '\\n', at) + 1;
      let end = option.or(text.find_byte(all, '|', line), 0);
      let days = zones.last(all, '|', at) + 1;
      let out = text.slice(all, days, option.or(text.find_byte(all, ' ', days), 0));
      option.Owned.some(Str, text.append_range(Str.push(out, ' '), all, line, end))
    }} else {{
      option.Owned.none(Str)
    }},
  }};
  let _ = Str.drop(all);
  let _ = Str.drop(what);
  r
}}

// The same for any name.
fn zones.find(ref name: Str) -> option.Owned(Str) {{
  match zones.link(name) {{
    none => zones.rule(name),
    some(real) => {{
      let r = zones.rule(real);
      let _ = Str.drop(real);
      r
    }},
  }}
}}
'''


def read(path):
    data = open(path, "rb").read()
    if data[:4] != b"TZif":
        return None
    n = struct.unpack(">6I", data[20:44])
    at = 44 + n[3] * 5 + n[4] * 6 + n[5] + n[2] * 8 + n[0] + n[1] + 44
    n = struct.unpack(">6I", data[at - 24:at])
    times = struct.unpack(f">{n[3]}q", data[at:at + 8 * n[3]])
    to = data[at + 8 * n[3]:at + 9 * n[3]]
    kinds = [struct.unpack(">iBB", data[at + 9 * n[3] + 6 * i:at + 9 * n[3] + 6 * i + 6])[:2] for i in range(n[4])]
    return times, [kinds[i] for i in to], kinds[0], data.rsplit(b"\n", 2)[1].decode()


def by_rule(rule):
    """What the rule alone says for a moment. Python reads it as it reads a file with nothing else."""
    import io
    import zoneinfo
    empty = b"TZif2" + bytes(15) + struct.pack(">6I", 0, 0, 0, 0, 1, 4)
    part = struct.pack(">iBB", 0, 0, 0) + b"UTC\0"
    z = zoneinfo.ZoneInfo.from_file(io.BytesIO(empty + part + empty + part + b"\n" + rule.encode() + b"\n"))
    import datetime
    epoch = datetime.datetime(1970, 1, 1, tzinfo=datetime.timezone.utc)

    def at(t):
        d = (epoch + datetime.timedelta(seconds=t)).astimezone(z)
        return int(d.utcoffset().total_seconds()), int(bool(d.dst()))
    return at


def rule_of(path):
    """The rule of a zone, and the day from which on it says the same as the file."""
    zone = read(path)
    if zone is None:
        return None
    times, kinds, first, rule = zone
    says = by_rule(rule)

    def file(t):
        i = bisect.bisect_right(times, t)
        return kinds[i - 1] if i else first
    # After the last change the file has the rule. Backwards from it to the last time at which the rule says something else: every half a day, and
    # around the changes of the file, since those of the rule may be only an hour away.
    if times:
        near = {t + 1800 * k for t in times for k in range(-8, 8)}
        for t in sorted(near | set(range(times[0] - 86400, times[-1], 43200)), reverse=True):
            if t < times[-1] and says(t)[0] != file(t)[0]:
                while t < times[-1] and says(t)[0] != file(t)[0]:
                    t += 1800
                return rule, max(0, t // 86400 + 1)
        if "," in rule:
            return rule, max(0, times[0] // 86400 + 1)
        return rule, 0
    return rule, -50000


def main():
    root = sys.argv[1]
    with open(os.path.join(root, "tzdata.zi")) as f:
        version = f.readline().split()[-1]
        link = {to: name for kind, name, to in (line.split() for line in f if line.startswith("L "))}
    others = collections.defaultdict(list)
    for name in sorted(link):
        real = link[name]
        while real in link:
            real = link[real]
        others[real].append(name)
    files_of = {}
    rules = collections.defaultdict(lambda: collections.defaultdict(list))
    for directory, _, files in os.walk(root):
        for f in files:
            path = os.path.join(directory, f)
            name = path[len(root):].strip("/")
            if name.split("/")[0] in ("right", "posix", "posixrules", "localtime", "Factory"):
                continue
            if name not in link:
                files_of[name] = path
    # Four at a time: it is half a minute of work.
    with multiprocessing.Pool(4) as pool:
        for name, found in zip(files_of, pool.map(rule_of, files_of.values(), chunksize=8)):
            if found:
                rules[found[0]][found[1]].append(name)
    lines = []
    for rule in sorted(rules):
        lines.append(rule + "".join(f"|{d} {' '.join(sorted(n))} " for d, n in sorted(rules[rule].items())))
    known = {name for days in rules.values() for names in days.values() for name in names}
    if not known.issuperset(others):
        sys.exit(f"no files for {sorted(set(others) - known)}")
    links = "".join(f"\\n{real} {' '.join(names)} " for real, names in sorted(others.items())) + "\\n"
    print(HEAD.format(version=version, links=links, table="\\n" + "\\n".join(lines) + "\\n"), end="")


main()
