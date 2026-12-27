#!/usr/bin/env python3
"""Compares modules of the library with Python, which has the same thing in its own library, or with a program that has it.

    python3 ci/data_test.py MODULE PROGRAM [--seed N]
    python3 ci/data_test.py --peers      whether all of PEERS work here; it ends with 1 if one does not

PROGRAM is crates/cli/tests/std/peer/MODULE.vow, built. For each MODULE there is a function below. What is not in Python itself is in PEERS and is
asked first for something it has to know. If it does not, a line that begins with `left out:` says so, and nothing is compared with it."""
import datetime
import os
import random
import re
import struct
import subprocess
import sys

cases = []


class Each:
    """The answer has a value for each of the `places`, the one of `want`; or one that `also(value, place)` allows. `pick`: the values in the answer."""

    def __init__(self, places, want, pick=str.split, also=lambda value, place: False):
        self.places, self.want, self.pick, self.also = places, want, pick, also

    def first(self, answer):
        """The first place with another value."""
        got = self.pick(answer)
        for place, a, b in zip(self.places, got, self.want):
            if a != b and not self.also(a, place):
                return f"{b} at {place}, where the answer is {a}"
        return None if len(got) == len(self.want) else f"{len(self.want)} values, not {len(got)}"

    def __call__(self, answer):
        return self.first(answer) is None


def told_by(want, answer):
    """What an answer should have been, for people."""
    if isinstance(want, str):
        return want
    if isinstance(want, Each):
        return want.first(answer)
    # What the function looks at: the values it was made with.
    names = want.__code__.co_varnames[:want.__code__.co_argcount][-len(want.__defaults__ or ()):] if want.__defaults__ else ()
    around = [*zip(names, want.__defaults__ or ()), *zip(want.__code__.co_freevars, (c.cell_contents for c in want.__closure__ or ()))]
    return "an answer that fits " + (", ".join(f"{k} = {v!r}"[:200] for k, v in around if not callable(v)) or f"line {want.__code__.co_firstlineno} of ci/data_test.py")


def same(op, a, b, want):
    """`want`: the answer, or a function that says whether an answer is right."""
    code = [x.encode() if isinstance(x, str) else bytes(x) for x in (a, b)]
    cases.append((op, *code, want))


# ----- What the comparisons need beside Python -----

def ask_zones():
    import zoneinfo
    open("/usr/share/zoneinfo/Europe/Berlin").close()
    summer = datetime.datetime(2026, 7, 1, tzinfo=zoneinfo.ZoneInfo("Europe/Berlin"))
    assert summer.utcoffset() == datetime.timedelta(hours=2)


def ask_protoc():
    import tempfile
    with tempfile.TemporaryDirectory() as dir:
        with open(os.path.join(dir, "in.proto"), "w") as f:
            f.write('syntax = "proto3"; message M { optional int32 n = 1; }')
        run = subprocess.run(["protoc", "--encode=M", "in.proto"], input=b"n: 0", capture_output=True, cwd=dir, timeout=60)
    assert run.stdout == b"\x08\x00", run.stderr.decode(errors="replace")


def ask_jwt():
    import jwt as py
    from cryptography.hazmat.primitives.asymmetric import ec
    key = ec.generate_private_key(ec.SECP256R1())
    assert py.decode(py.encode({"n": 1}, key, "ES256"), key.public_key(), ["ES256"]) == {"n": 1}


def ask_dateutil():
    # Its parser is loaded only when a rule has an UNTIL.
    from dateutil import rrule as dr
    assert len(list(dr.rrulestr("FREQ=DAILY;UNTIL=20300103T000000", dtstart=datetime.datetime(2030, 1, 1)))) == 3


PEERS = {"the files of time zones": ask_zones, "protoc": ask_protoc, "PyJWT with cryptography": ask_jwt, "dateutil": ask_dateutil}


def fault(peer):
    """Why a peer does not work, or None. A package that is there in part can raise anything."""
    try:
        PEERS[peer]()
    except KeyboardInterrupt:
        raise
    except BaseException as e:
        return f"{peer}: {type(e).__name__}: {e}".strip().replace("\n", " ")


def need(peer):
    if why := fault(peer):
        print(f"left out: {why}")
        sys.exit(0)


def finish(program):
    lines = "".join(f"{op} {a.hex() or '-'} {b.hex() or '-'}\n" for op, a, b, _ in cases)
    run = subprocess.run([program], input=lines.encode(), capture_output=True, timeout=200)
    if run.returncode:
        sys.exit(f"the program ended with {run.returncode}: {run.stderr.decode(errors='replace')}")
    got = run.stdout.decode("utf-8", "surrogateescape").split("\n")[:-1]
    if len(got) != len(cases):
        sys.exit(f"{len(got)} answers to {len(cases)} questions")
    wrong = 0
    for (op, a, b, want), answer in zip(cases, got):
        if not (want(answer) if callable(want) else want == answer):
            wrong += 1
            if wrong <= 10:
                print(f"{op} {a[:300]} {b[:300]}\n  got  {answer[:600]}\n  want {told_by(want, answer)[:600]}")
    print(f"{len(cases)} cases, {wrong} wrong")
    sys.exit(1 if wrong else 0)


# ----- std/zone.vow -----

def zone_changes(name):
    """The times at which the offset or the name of a zone changes: a search in steps of a week."""
    import zoneinfo
    z, epoch = zoneinfo.ZoneInfo(name), datetime.datetime(1970, 1, 1, tzinfo=datetime.timezone.utc)

    def kind(t):
        d = (epoch + datetime.timedelta(seconds=t)).astimezone(z)
        return d.utcoffset(), d.tzname()
    out, step = [], 86400 * 7
    t = -4_000_000_000
    now = kind(t)
    while t < 2_600_000_000:
        next = kind(t + step)
        if next != now:
            a, b = t, t + step
            while b - a > 1:
                mid = (a + b) // 2
                a, b = (mid, b) if kind(mid) == now else (a, mid)
            out.append(b)
        t, now = t + step, next
    return out


def zones_version(root):
    """`2026f`, or None. Linux has it in the first line of a file, macOS as a file."""
    for name in "tzdata.zi", "+VERSION":
        try:
            with open(os.path.join(root, name)) as f:
                return f.readline().split()[-1]
        except (OSError, IndexError):
            pass
    return None


def zone(rnd):
    import multiprocessing
    import zoneinfo
    root = "/usr/share/zoneinfo"
    need("the files of time zones")
    utc = datetime.timezone.utc
    epoch = datetime.datetime(1970, 1, 1, tzinfo=utc)
    low, high = -4_000_000_000, 5_000_000_000

    def kind(z, t):
        d = (epoch + datetime.timedelta(seconds=t)).astimezone(z)
        return int(d.utcoffset().total_seconds()), d.tzname()

    def told(z, t):
        """A clock that shows `t`: the moments, by both values of `fold`."""
        d = datetime.datetime(1970, 1, 1) + datetime.timedelta(seconds=t)
        both = []
        for fold in (0, 1):
            m = d.replace(tzinfo=z, fold=fold)
            both.append(int((m.astimezone(utc) - epoch).total_seconds()))
        back = [(epoch + datetime.timedelta(seconds=x)).astimezone(z).replace(tzinfo=None) == d for x in both]
        def put(x):
            offset = kind(z, x)[0]
            return f"{x}/{int(offset / 60)} "
        if both[0] == both[1]:
            return put(both[0])
        return ("" if all(back) else "-") + put(both[0]) + put(both[1])

    def kinds_in(answer):
        """Offsets and names, without whether it is summer."""
        w = answer.split()
        return [(int(a), b) for a, b in zip(w[::3], w[1::3])]
    names = sorted(n for n in zoneinfo.available_timezones() if n not in ("Factory", "localtime"))
    same("kind", "Europe/Nowhere", "0", "missing")
    same("kind", "../zoneinfo/UTC", "0", "missing")
    same("kind", "/etc/localtime", "0", "missing")
    # Links have the same file.
    seen = {}
    for name in names:
        seen.setdefault(open(os.path.join(root, name), "rb").read(), name)
    with multiprocessing.Pool(4) as pool:
        all_changes = pool.map(zone_changes, seen.values(), chunksize=8)
    changes = dict(zip(seen, all_changes))
    changes_of = {name: changes[open(os.path.join(root, name), "rb").read()] for name in names}
    for name, at in zip(seen.values(), all_changes):
        z = zoneinfo.ZoneInfo(name)
        times = sorted({t + d for t in at for d in (-1, 0, 1)} | {rnd.randint(low, high) for _ in range(20)})
        answers = [kind(z, t) for t in times]
        words = " ".join(map(str, times))
        same("kind", name, words, Each(times, answers, kinds_in))
        shown = sorted({t + kind(z, t + e)[0] + d for t in at for e in (-1, 0) for d in (-1, 0, 1, -1800, 1800)})
        same("local", name, " ".join(map(str, shown)), "".join(told(z, t) for t in shown))
        after = [t for t in at if t > 0]
        if after:
            # Each change of the file is found from the one before. A file can have changes of which none of both sees something.
            same("next", name, " ".join(str(t - 1) for t in after), " ".join(map(str, after)) + " ")
    # The table in the compiler is right from some day in the past on. Countries change their rules, so it is compared with files of its own version only.
    now = 1_850_000_000
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "std", "zones.vow")) as f:
        table = f.read()
    ours, theirs = re.search(r"version (\w+) of the", table)[1], zones_version(root)
    if ours != theirs:
        print(f"left out: the table of time zones, which is version {ours}; the files here are {theirs or 'of an unknown version'}")
    for name in names if ours == theirs else []:
        # Their files say on which days Ramadan begins until 2086, which is no rule.
        if name in ("Asia/Gaza", "Asia/Hebron"):
            continue
        z = zoneinfo.ZoneInfo(name)
        days = [rnd.randint(-1_000_000_000, high) for _ in range(300)]
        want = [str(kind(z, t)[0]) for t in days]
        # Before the rule began the table says that it does not know.
        same("today", name, " ".join(map(str, days)), Each(days, want, also=lambda value, t: value == "1" and t < now))
        if len(changes_of[name]):
            # Zones that share a rule since 1970 can have a past of their own, as in the files of macOS. So nothing is said of it.
            same("today", name, "-1 -1000000000", Each([-1, -1000000000], ["1", "1"]))
    # Old names, for which not every system has files (Ubuntu has them in a package of its own): they are known all the same.
    links = [line.split() for line in re.search(r'fn zones\.links\(\).*?"\\n(.*?)\\n"', table, re.S)[1].split("\\n")]
    assert ["America/New_York", "US/Eastern"] in links and len(links) > 90
    for real, *others in links:
        for name in others:
            z = zoneinfo.ZoneInfo(name if name in names else real)
            times = [rnd.randint(low, high) for _ in range(40)]
            answers = [kind(z, t) for t in times]
            words = " ".join(map(str, times))
            same("kind", name, words, Each(times, answers, kinds_in))
            days = [t for t in times if t > now and ours == theirs]
            want = [str(kind(z, t)[0]) for t in days]
            same("today", name, " ".join(map(str, days)), Each(days, want))
    for bad in ["", "A", "AB3", "ABC", "ABC3DEF,", "ABC3DEF,M3.2.0", "ABC3DEF,M13.2.0,M1.1.1", "ABC3DEF,M3.2.0,M11.1.0x", "ABC168", "ABC3:60",
                "<AB>3", "<ABC3", "ABC3DEF,J0,J3", "ABC3DEF,366,3", "ABC3DEF,M3.6.0,M1.1.1", "ABC3DEF,M3.1.7,M1.1.1"]:
        same("rule", bad, "0", "broken")


# ----- std/dates.vow -----

def dates(rnd):
    import calendar
    import zoneinfo
    epoch = datetime.datetime(1970, 1, 1, tzinfo=datetime.timezone.utc)
    parts = ["%Y", "%y", "%m", "%B", "%b", "%d", "%j", "%H", "%I", "%p", "%M", "%S", "%f", "%A", "%a", "%u", "%w", "%G", "%V", "%U", "%W", "%z",
             "%:z", "%%", "%-d", "%-m", "%-H", "%-I", "%-j", "%e", "%F", "%T", "%R", "%D", " ", "-", "/", "x%", "%Q", "%-", "\u00e9", "%_d", "%s", "%n%t"]
    low = int((datetime.datetime(1000, 1, 1, tzinfo=datetime.timezone.utc) - epoch).total_seconds())
    high = int((datetime.datetime(9999, 12, 30, tzinfo=datetime.timezone.utc) - epoch).total_seconds())

    def moment():
        t, us, off = rnd.randint(low + 90000, high), rnd.choice([0, rnd.randrange(10**6)]), rnd.choice([0, 0, rnd.randint(-1439, 1439)])
        d = (epoch + datetime.timedelta(seconds=t, microseconds=us)).astimezone(datetime.timezone(datetime.timedelta(minutes=off)))
        return t, us, off, d

    def strftime(d, pattern):
        """That of Windows refuses the last two digits of a year before 1900."""
        if sys.platform == "win32":
            pattern = pattern.replace("%D", "%m/%d/%y").replace("%y", f"{d.year % 100:02}")
        return d.strftime(pattern)

    def written(d, t, pattern):
        """C has no `%s` for a moment elsewhere, and leaves codes that it does not know in its own way."""
        out, rest = "", list(pattern)
        for p in pattern:
            if p in (" ", "-", "/", "\u00e9", "x%", "%Q", "%-"):
                out += p
            elif p == "%s":
                out += str(t)
            elif sys.platform == "win32" and p[:2] in ("%-", "%_"):
                # The C library of Windows does not know these.
                out += strftime(d, "%" + p[2:]).lstrip("0").rjust(2 if p[1] == "_" else 1, " " if p[1] == "_" else "0")
            else:
                out += strftime(d, p)
        return out

    for _ in range(12000):
        t, us, off, d = moment()
        # A `%` or `%-` alone would join with what follows.
        pattern = [p for q in rnd.choices(parts, k=rnd.randint(1, 5)) for p in ((q, " ") if q in ("x%", "%-") else (q,))]
        same("format", f"{t} {us * 1000} {off}", "".join(pattern), written(d, t, pattern).replace("\n", "\u0001") if "%n%t" not in pattern else " ".join(["skip"]))
    # Line ends in an answer would end it.
    cases[:] = [c for c in cases if c[3] != "skip"]

    readable = [["%Y-%m-%d", "%d.%m.%Y", "%d %B %Y", "%b %d, %Y", "%A, %d %b %Y", "%y%m%d", "%Y%m%d", "%m/%d/%y", "%Y %j", "%G-W%V-%u", "%D", "%F", "%Y-%m"],
                [" ", "T", "  at ", ", "], ["%H:%M:%S", "%I:%M %p", "%I:%M:%S %p", "%H%M%S", "%H:%M:%S.%f", "%T", "%R", "%H"], ["", " %z", "%z", " %:z"]]
    short = {"%F": "%Y-%m-%d", "%T": "%H:%M:%S", "%R": "%H:%M", "%D": "%m/%d/%y", "%:z": "%z"}
    for _ in range(12000):
        t, us, off, d = moment()
        pattern = "".join(map(rnd.choice, readable)) if rnd.random() < 0.8 else rnd.choice(readable[0])
        plain = pattern
        for a, b in short.items():
            plain = plain.replace(a, b)
        s = strftime(d, pattern.replace("%:z", "%z") if rnd.random() < 0.5 else pattern)
        # Python tries other ways to part digits without anything between them, where this module reads as many as there may be.
        packed = "%m%d" in pattern or "%H%M" in pattern
        if rnd.random() < 0.3 and not packed:
            # Python takes letters of a pattern in any case, too.
            s = rnd.choice([s.replace(" 0", " "), s.replace("-0", "-")] + ([s.upper(), s.lower()] if not set("TWat") & set(re.sub("%:?.", "", pattern)) else []))
        if rnd.random() < 0.4 and not packed:
            i = rnd.randrange(len(s) + 1)
            s = s[:i] + rnd.choice(["", "0", "9", "3", " ", "-", ":", "x", "+", "31", "Mon"]) + s[i + rnd.randint(0, 2):]
        # And these it takes in another way: nine digits of a second here, an offset of hours alone or with seconds, a space for a zero, short names
        # for `%B`.
        if re.search(r"\.\d{7}|[+-]\d\d$|[/.-] \d|^ |[+-]\d{6}$", s) or "%B" in pattern and re.search("(jan|feb|mar|apr|jun|jul|aug|sep|oct|nov|dec) ", s.lower()):
            continue
        try:
            m = datetime.datetime.strptime(s, plain)
            if m.year < 1000 and "%Y" in plain or m.year == 1900:
                continue
            offset = m.utcoffset() or datetime.timedelta()
            if offset.seconds % 60 or offset.microseconds:
                continue
            x = m.replace(tzinfo=datetime.timezone.utc) - offset - epoch
            want = f"{x.days * 86400 + x.seconds} {x.microseconds * 1000} {offset.days * 1440 + offset.seconds // 60}"
            # Python does not look whether the weekday is right.
            if "%A" in plain and not s.lower().startswith(m.strftime("%a").lower()):
                want = "wrong"
        except ValueError:
            want = "wrong"
        same("parse", s, pattern, want)

    for _ in range(4000):
        d = datetime.date.fromordinal(rnd.randint(1, 3652059 - 7))
        y, w, k = d.isocalendar()
        same("week", str(d.toordinal() - 719163), "", f"{y} {w} {k} {datetime.date(y, 12, 28).isocalendar()[1]}")
        # Months and days between dates, counted one by one.
        e = datetime.date.fromordinal(max(1, min(3652059, d.toordinal() + rnd.randint(-1500, 1500))))

        def later(n):
            i = d.year * 12 + d.month - 1 + n
            return datetime.date(i // 12, i % 12 + 1, min(d.day, calendar.monthrange(i // 12, i % 12 + 1)[1])) if 12 <= i < 119988 else None
        sign, n = (1 if d <= e else -1), 0
        while later(n + sign) and (e - later(n + sign)).days * sign >= 0:
            n += sign
        if 1 < d.year < 9990:
            same("between", f"{d.year} {d.month} {d.day} {e.year} {e.month} {e.day}", "", f"{n} {(e - later(n)).days}")

    if why := fault("the files of time zones"):
        print(f"left out: {why}")
    else:
        utc = datetime.timezone.utc
        for _ in range(4000):
            name = rnd.choice(["Europe/Berlin", "America/New_York", "Australia/Lord_Howe", "Asia/Kolkata", "America/Sao_Paulo", "Pacific/Apia"])
            z = zoneinfo.ZoneInfo(name)
            t = rnd.randint(0, 4 * 10**9)
            if rnd.random() < 0.5:
                # Near a change of clocks in Berlin.
                t = rnd.choice([1774746000, 1792976400, 1761440400]) + rnd.randint(-90000, 90000)
            d = (epoch + datetime.timedelta(seconds=t)).astimezone(z)
            months, days, seconds = rnd.choice([0, 0, rnd.randint(-30, 30)]), rnd.choice([0, 1, -1, rnd.randint(-400, 400)]), rnd.choice([0, rnd.randint(-100000, 100000)])
            i = d.year * 12 + d.month - 1 + months
            m = d.replace(year=i // 12, month=i % 12 + 1, day=min(d.day, calendar.monthrange(i // 12, i % 12 + 1)[1]), fold=0) + datetime.timedelta(days=days)
            if not months and not days:
                m = d
            end = (m.astimezone(utc) + datetime.timedelta(seconds=seconds)).astimezone(z)
            want = f"{int((end - epoch).total_seconds())} 0 {int(end.utcoffset().total_seconds() // 60)} {d.strftime('%Y-%m-%d %H:%M:%S %z %Z')}"
            same("zone", f"{t} {months} {days} {seconds}", name, want)

    for text, want in {"P1Y2M10DT2H30M": "14 10 9000 0", "P2W": "0 14 0 0", "-P1D": "0 -1 0 0", "PT0.25S": "0 0 0 250000000", "PT-0.25S": "0 0 0 -250000000",
                       "PT1M-0.5S": "0 0 59 500000000", "PT-1M0.5S": "0 0 -59 -500000000", "P-1Y1D": "-12 1 0 0", "-PT1,5S": "0 0 -1 -500000000", "+P1M": "1 0 0 0",
                       "PT36H": "0 0 129600 0", "P1M1D": "1 1 0 0", "PT1M": "0 0 60 0"}.items():
        same("span", text, "", want + " true")
    for text in ["", "P", "PT", "P1", "1D", "P1DT", "P1H", "PT1D", "P1D1Y", "P1D1D", "P1.5D", "PT1.S", "PT.5S", "P1S", "p1d", "P1D ", "P--1D", "PT1S1S", "P123456789012D", "PTT1S"]:
        same("span", text, "", "none")
    units = {"d": 86400 * 10**9, "h": 3600 * 10**9, "m": 60 * 10**9, "s": 10**9, "ms": 10**6, "us": 10**3, "ns": 1}
    from fractions import Fraction
    for _ in range(3000):
        some = sorted(rnd.sample(range(7), rnd.randint(1, 4)))
        x, s = 0, ""
        for i in some:
            name = list(units)[i]
            n = str(rnd.choice([0, 1, 59, rnd.randrange(1000), rnd.randrange(10**7)]))
            if rnd.random() < 0.2:
                n += "." + str(rnd.randrange(1, 1000))
            x += int(Fraction(n) * units[name])
            s += n + name
        minus = rnd.random() < 0.3
        want = str(-x if minus else x)
        same("duration", ("-" if minus else "") + s, "", (lambda got, w=want: got.startswith(w + " ") and got.endswith(" true")) if x < 2**63 else "none")
    for text in ["", "-", "1", "1x", "h", "1h1h", "1m1h", "1.h", ".5h", "1 h", "106752d", "9223372036854775808ns", "-9223372036854775809ns", "99999999999999999999ns", "100000000000000000000000d", "-106751d23h47m16.854775809s", "9223372036s854775808ns",
                 "1us1ms", "--1s"]:
        same("duration", text, "", "none")
    for text, want in {"106751d23h47m16.854775807s": "106751d23h47m16.854775807s", "-106751d23h47m16.854775808s": "-106751d23h47m16.854775808s", "-9223372036854775808ns": "-106751d23h47m16.854775808s", "9223372036854775807ns": "106751d23h47m16.854775807s",
                       "1000000000000000000ns": "11574d1h46m40s", "00000000000000000000001s": "1s", "90m": "1h30m", "1500ms": "1.5s", "1500us": "1.5ms", "0s": "0s", "36h": "1d12h", "60s": "1m"}.items():
        same("duration", text, "", lambda got, w=want: got.split()[1:2] == [w])


# ----- std/cron.vow -----

def cron(rnd):
    """A search over all minutes after a moment. What each one is due for is said as in the first lines of std/cron.vow."""
    import zoneinfo
    need("the files of time zones")
    utc = datetime.timezone.utc
    epoch = datetime.datetime(1970, 1, 1, tzinfo=utc)
    limits = [(0, 59), (0, 23), (1, 31), (1, 12), (0, 7)]
    months, days = "JAN FEB MAR APR MAY JUN JUL AUG SEP OCT NOV DEC".split(), "SUN MON TUE WED THU FRI SAT".split()

    def field(k):
        lo, hi = limits[k]
        what, out = rnd.random(), set()
        if what < (0.3 if k < 2 else 0.6):
            return "*", set(range(lo, hi + 1))
        texts = []
        for _ in range(rnd.choice([1, 1, 2, 3])):
            a, b, step = sorted([rnd.randint(lo, hi), rnd.randint(lo, hi)]) + [rnd.randint(1, 20)]
            name = (lambda n: rnd.choice([str(n), months[n - 1].lower()])) if k == 3 else (lambda n: rnd.choice([str(n), days[n % 7]]) if n < 7 else "7") if k == 4 else str
            text, values = rnd.choice([(name(a), {a}), (f"{name(a)}-{name(b)}", set(range(a, b + 1))), (f"{a}-{b}/{step}", set(range(a, b + 1, step))),
                                       (f"*/{step}", set(range(lo, hi + 1, step))), (f"{a}/{step}", set(range(a, hi + 1, step)))])
            texts.append(text)
            out |= values
        return ",".join(texts), out

    zones = ["Europe/Berlin", "America/New_York", "Australia/Lord_Howe", "UTC", "America/St_Johns", "Asia/Kolkata"]
    changes = {n: [t for t in zone_changes(n) if 1_500_000_000 < t < 1_800_000_000] for n in zones}
    offsets = {}
    for _ in range(1500):
        name = rnd.choice(zones)
        z = zoneinfo.ZoneInfo(name)
        t = rnd.choice(changes[name]) + rnd.randint(-30000, 30000) if changes[name] and rnd.random() < 0.8 else rnd.randint(1_500_000_000, 1_800_000_000)
        fields = [field(k) for k in range(5)]
        if rnd.random() < 0.5:
            # Jobs at night, where clocks change.
            fields[1] = rnd.choice([("2", {2}), ("1-3", {1, 2, 3}), ("*", set(range(24))), ("0,2", {0, 2}), ("*/2", set(range(0, 24, 2)))])
        minutes, hours, dom, month, dow = [f[1] for f in fields]
        dow = {d % 7 for d in dow}
        either = fields[2][0][0] != "*" and fields[4][0][0] != "*"

        def due_day(d):
            a, b = d.day in dom, (d.weekday() + 1) % 7 in dow
            return d.month in month and (a or b if either else a and b)
        end = t + 3 * 86400
        found = None
        if len(hours) == 24:
            for x in range(t // 60 * 60 + 60, end, 60):
                d = (epoch + datetime.timedelta(seconds=x)).astimezone(z)
                if d.minute in minutes and due_day(d):
                    found = x
                    break
        else:
            shown = (epoch + datetime.timedelta(seconds=t)).astimezone(z).replace(tzinfo=None, second=0) - datetime.timedelta(hours=5)
            for k in range(3 * 1440 + 400):
                d = shown + datetime.timedelta(minutes=k)
                if d.minute in minutes and d.hour in hours and due_day(d):
                    x = int((d.replace(tzinfo=z, fold=0).astimezone(utc) - epoch).total_seconds())
                    if x > t and (found is None or x < found):
                        found = x
        want = str(found) if found and found < end - 40000 else (lambda got, end=end: got == "never" or int(got) >= end - 40000)
        same("next", " ".join(f[0] for f in fields), f"{t} {name}", want)
    for text, want in {"* * * *": 0, "* * * * * *": 0, "": 0, "60 * * * *": 1, "* 24 * * *": 2, "* * 0 * *": 3, "* * 32 * *": 3, "* * * 13 * ": 4, "* * * 0 *": 4, "* * * * 8": 5,
                       "*/0 * * * *": 1, "1- * * * *": 1, "5-1 * * * *": 1, "a * * * *": 1, "1,,2 * * * *": 1, "1, * * * *": 1, "* * * foo *": 4, "-1 * * * *": 1, "@never": 0,
                       "* * * * mon-fri-sat": 5, "1/ * * * *": 1, "** * * * *": 1}.items():
        same("next", text, "0 UTC", f"wrong {want}")
    same("next", "0 0 30 2 *", "0 UTC", "never")
    same("next", "0 0 29 2 *", "3981744000 UTC", "4233686400")  # Not 2100, which is no leap year: from 2096 to 2104.
    same("next", "@yearly", "1767225600 UTC", "1798761600")


# ----- std/unicode.vow -----

def unicode(rnd):
    """The test files of Unicode, from the directory in the variable UCD: NormalizationTest.txt, GraphemeBreakTest.txt and WordBreakTest.txt of
    https://www.unicode.org/Public/17.0.0/ucd/. `peer/unicode.mjs` compares with Node."""
    if "UCD" not in os.environ:
        print("left out: the variable UCD is not set")
        sys.exit(0)
    root = os.environ["UCD"]

    def text(codes):
        return "".join(chr(int(c, 16)) for c in codes.split())

    for line in open(os.path.join(root, "NormalizationTest.txt"), encoding="utf-8"):
        columns = line.split("#")[0].split(";")
        if len(columns) > 5:
            c = [text(x) for x in columns[:5]]
            for form, out, all in (("nfc", c[1], c[:3]), ("nfd", c[2], c[:3]), ("nfkc", c[3], c), ("nfkd", c[4], c)):
                for x in all:
                    same(form, x, "", out.encode().hex())
            for x in c[3:]:
                same("nfc", x, "", c[3].encode().hex())
    for name, op in (("GraphemeBreakTest.txt", "clusters"), ("WordBreakTest.txt", "pieces")):
        for line in open(os.path.join(root, name), encoding="utf-8"):
            line = line.split("#")[0].strip().strip("\u00f7").strip()
            if line:
                pieces = [text(x.replace("\u00d7", " ")) for x in line.split("\u00f7")]
                same(op, "".join(pieces), "", "".join(x + "|" for x in pieces).encode().hex())


# ----- std/yaml.vow -----

def yaml(rnd):
    """JSON is YAML, too, so it reads as itself; what is written reads back; damaged texts get an answer. `yaml_test.py` has the test suite."""
    import json
    from yaml_test import value
    for _ in range(4000):
        v = value(rnd, 4)
        text = json.dumps(v, ensure_ascii=rnd.random() < 0.5)
        same("parse", text, "", lambda got, v=v: json.loads(got) == v)
        same("again", text, "", lambda got, v=v: json.loads(got) == v)
    signs = ["- ", ": ", "? ", "\n", "\n  ", "\n ", "&a ", "*a", "!t ", "|\n", ">-\n", "'", '"', "[", "]", "{", "}", ",", "# ", "a", "b: ", "<<: ", "---", "...", "%", "\t", "\r", "\\", "\x00", "\u00e4"]
    for _ in range(20000):
        same("parse", "".join(rnd.choice(signs) for _ in range(rnd.randrange(1, 25))), "", lambda got: True)
    for _ in range(2000):
        same("damaged", json.dumps(value(rnd, 4)), str(rnd.randrange(10**9)), lambda got: True)


# ----- std/pack.vow, std/msgpack.vow and std/cbor.vow -----
#
# A value here is a pair of a kind and what it holds. `Bad` is raised where the bytes are no value.

class Bad(Exception):
    pass


def packed_value(rnd, depth, tags):
    """A random value: whole numbers and lengths around the places where the form changes."""
    k = rnd.randrange(11 if depth else 7)
    near = [0, 1, 23, 24, 31, 32, 127, 128, 255, 256, 65535, 65536, 2**31, 2**32 - 1, 2**32, 2**63 - 1, 2**63, 2**64 - 1]
    if k == 0:
        return "null", None
    if k == 1:
        return "bool", rnd.random() < 0.5
    if k == 2:
        n = rnd.choice(near) if rnd.random() < 0.6 else rnd.getrandbits(rnd.randrange(1, 65))
        low = 2**64 if tags else 2**63
        return "int", n if rnd.random() < 0.5 or n + 1 > low else -1 - n
    if k == 3:
        x = rnd.choice([0.0, -0.0, 1.5, 65504.0, 65536.0, 2.0**-24, 2.0**-25, 2.0**-14, 3 * 2.0**-24, 0.1, 1e300, 2.0**-149, 2.0**-150, 2.0**-126, 3.4028234663852886e38, float("inf"), float("-inf"), 5e-324,
                        struct.unpack(">f", rnd.randbytes(4))[0], struct.unpack(">e", rnd.randbytes(2))[0], struct.unpack(">d", rnd.randbytes(8))[0]])
        return "num", x
    n = rnd.choice([0, 1, 2, 3, 4, 5, 8, 16, 17, 23, 24, 31, 32, 33]) if rnd.random() < 0.97 else rnd.choice([255, 256, 65535, 65536])
    if k == 4:
        return "text", ("\u00e4" * (n // 2) + "a" * (n % 2))
    if k == 5:
        return "bytes", rnd.randbytes(n)
    if k == 6:
        if tags:
            return rnd.choice([("simple", rnd.choice([0, 19, 23, 32, 255])), ("tag", (rnd.choice(near), packed_value(rnd, 0, tags)))])
        return "ext", (rnd.randrange(-128, 128), rnd.randbytes(n))
    n = rnd.choice([0, 1, 2, 3]) if depth < 3 or rnd.random() < 0.9 else rnd.choice([15, 16, 23, 24, 256])
    if k < 9:
        return "list", [packed_value(rnd, depth - 1, tags) for _ in range(n)]
    return "map", [(packed_value(rnd, rnd.randrange(2) if depth > 1 else 0, tags), packed_value(rnd, depth - 1, tags)) for _ in range(n)]


def packed_show(v):
    kind, x = v
    if kind == "null":
        return "null"
    if kind == "bool":
        return "true" if x else "false"
    if kind == "int":
        return str(x) if -2**63 <= x < 2**63 else f"B{x:x}" if x > 0 else f"B-{-1 - x:x}"
    if kind == "num":
        return "nan" if x != x else f"f{struct.unpack('>Q', struct.pack('>d', x))[0]:x}"
    if kind == "text":
        return "t" + x.encode().hex()
    if kind == "bytes":
        return "b" + x.hex()
    if kind == "simple":
        return f"s{x}"
    if kind == "ext":
        return f"e{x[0]}:{x[1].hex()}"
    if kind == "tag":
        return f"g{x[0]:x}:{packed_show(x[1])}"
    if kind == "list":
        return "[" + "".join(packed_show(y) + "," for y in x) + "]"
    return "{" + "".join(packed_show(k) + ":" + packed_show(y) + "," for k, y in x) + "}"


def floats(x, half):
    """The forms of a float that are exact, the shortest first."""
    out, x = [], x if x == x else float("nan")
    for size, code in ((2, ">e"), (4, ">f"), (8, ">d")) if half else ((4, ">f"), (8, ">d")):
        try:
            b = struct.pack(code, x)
        except OverflowError:
            continue
        if x != x or struct.unpack(code, b)[0] == x:
            out.append(b)
    return out


def msgpack_write(v, pick):
    """`pick` chooses among the forms, which are in the order of their length."""
    kind, x = v

    def head(n, forms):
        return pick([bytes([first]) + (n % 256**size).to_bytes(size, "big") if size else bytes([first]) for first, size, good in forms if good])
    if kind == "null":
        return b"\xc0"
    if kind == "bool":
        return b"\xc3" if x else b"\xc2"
    if kind == "int":
        return head(x, [(x % 256, 0, -32 <= x < 128)] + [(0xcc + k, 1 << k, 0 <= x < 256 ** (1 << k)) for k in range(4)]
                    + [(0xd0 + k, 1 << k, -(256 ** (1 << k)) // 2 <= x < 256 ** (1 << k) // 2) for k in range(4)])
    if kind == "num":
        return pick([bytes([0xca if len(b) == 4 else 0xcb]) + b for b in floats(x, False)])
    if kind == "ext":
        n = len(x[1])
        return head(n, [(0xd4 + k, 0, n == 1 << k) for k in range(5)] + [(0xc7 + k, 1 << k, n < 256 ** (1 << k)) for k in range(3)]) + bytes([x[0] % 256]) + x[1]
    if kind == "text":
        n = len(x.encode())
        return head(n, [(0xa0 + n % 32, 0, n < 32)] + [(0xd9 + k, 1 << k, n < 256 ** (1 << k)) for k in range(3)]) + x.encode()
    if kind == "bytes":
        return head(len(x), [(0xc4 + k, 1 << k, len(x) < 256 ** (1 << k)) for k in range(3)]) + x
    n = len(x)
    if kind == "list":
        return head(n, [(0x90 + n % 16, 0, n < 16), (0xdc, 2, n < 65536), (0xdd, 4, True)]) + b"".join(msgpack_write(y, pick) for y in x)
    return head(n, [(0x80 + n % 16, 0, n < 16), (0xde, 2, n < 65536), (0xdf, 4, True)]) + b"".join(msgpack_write(k, pick) + msgpack_write(y, pick) for k, y in x)


def msgpack_read(s, i, depth=256):
    def take(i, n):
        if i + n > len(s):
            raise Bad
        return s[i:i + n], i + n

    def string(i, n):
        b, i = take(i, n)
        try:
            return ("text", b.decode()), i
        except UnicodeDecodeError:
            raise Bad from None

    def many(i, n, pairs):
        if depth <= 1:
            raise Bad
        out = []
        for _ in range(n * (2 if pairs else 1)):
            v, i = msgpack_read(s, i, depth - 1)
            out.append(v)
        return (("map", list(zip(out[::2], out[1::2]))) if pairs else ("list", out)), i
    (b,), i = take(i, 1)
    if b < 0x80 or b >= 0xe0:
        return ("int", b if b < 0x80 else b - 256), i
    if b < 0xa0:
        return many(i, b % 16, b < 0x90)
    if b < 0xc0:
        return string(i, b % 32)
    if b in (0xc0, 0xc1, 0xc2, 0xc3):
        if b == 0xc1:
            raise Bad
        return (("null", None) if b == 0xc0 else ("bool", b == 0xc3)), i
    if 0xca <= b <= 0xcb:
        d, i = take(i, 4 if b == 0xca else 8)
        return ("num", struct.unpack(">f" if b == 0xca else ">d", d)[0]), i
    if 0xcc <= b <= 0xd3:
        d, i = take(i, 1 << b % 4)
        return ("int", int.from_bytes(d, "big", signed=b >= 0xd0)), i
    if 0xd4 <= b <= 0xd8:
        size = 1 << b - 0xd4
    else:
        d, i = take(i, {0xc4: 1, 0xc5: 2, 0xc6: 4, 0xc7: 1, 0xc8: 2, 0xc9: 4, 0xd9: 1, 0xda: 2, 0xdb: 4, 0xdc: 2, 0xdd: 4, 0xde: 2, 0xdf: 4}[b])
        size = int.from_bytes(d, "big")
    if b in (0xc4, 0xc5, 0xc6):
        d, i = take(i, size)
        return ("bytes", d), i
    if b < 0xd9:
        k, i = take(i, 1)
        d, i = take(i, size)
        return ("ext", (int.from_bytes(k, "big", signed=True), d)), i
    return string(i, size) if b < 0xdc else many(i, size, b >= 0xde)


def cbor_write(v, pick, sort=False):
    kind, x = v

    def head(major, n):
        forms = [bytes([major << 5 | n])] if n < 24 else []
        return pick(forms + [bytes([major << 5 | 24 + k]) + n.to_bytes(1 << k, "big") for k in range(4) if n < 256 ** (1 << k)])
    if kind in ("null", "bool"):
        return {None: b"\xf6", True: b"\xf5", False: b"\xf4"}[x]
    if kind == "simple":
        return bytes([0xe0 + x]) if x < 24 else bytes([0xf8, x])
    if kind == "int":
        return head(0, x) if x >= 0 else head(1, -1 - x)
    if kind == "num":
        return pick([bytes([{2: 0xf9, 4: 0xfa, 8: 0xfb}[len(b)]]) + b for b in floats(x, True)])
    if kind == "tag":
        return head(6, x[0]) + cbor_write(x[1], pick, sort)
    if kind in ("text", "bytes"):
        b, major = (x.encode(), 3) if kind == "text" else (x, 2)
        parts = [b[i:i + 6] for i in range(0, len(b), 6)]
        return pick([head(major, len(b)) + b, bytes([major << 5 | 31]) + b"".join(head(major, len(p)) + p for p in parts) + b"\xff"])
    if kind == "list":
        all = b"".join(cbor_write(y, pick, sort) for y in x)
        return pick([head(4, len(x)) + all, b"\x9f" + all + b"\xff"])
    all = [cbor_write(k, pick, sort) + cbor_write(y, pick, sort) for k, y in x]
    if sort:
        all = [a for _, _, a in sorted((cbor_write(k, pick, sort), i, a) for i, ((k, _), a) in enumerate(zip(x, all)))]
    return pick([head(5, len(x)) + b"".join(all), b"\xbf" + b"".join(all) + b"\xff"])


def cbor_read(s, i, depth=256, stop=False):
    def take(i, n):
        if i + n > len(s):
            raise Bad
        return s[i:i + n], i + n
    (b,), i = take(i, 1)
    major, info, n = b >> 5, b & 31, b & 31
    if b == 255 and stop:
        return None, i
    if 24 <= info < 28:
        d, i = take(i, 1 << info - 24)
        n = int.from_bytes(d, "big")
    if 27 < info < 31 or (info == 31 and major not in (2, 3, 4, 5)):
        raise Bad
    if major < 2:
        return ("int", n if major == 0 else -1 - n), i
    if major < 4:
        if info < 31:
            d, i = take(i, n)
        else:
            d = b""
            while take(i, 1)[0] != b"\xff":
                if s[i] >> 5 != major or s[i] & 31 == 31:
                    raise Bad
                part, i = cbor_read(s, i, depth)
                d += part[1].encode() if major == 3 else part[1]
            i += 1
        if major == 2:
            return ("bytes", d), i
        try:
            return ("text", d.decode()), i
        except UnicodeDecodeError:
            raise Bad from None
    if major == 6:
        if depth <= 0:
            raise Bad
        v, i = cbor_read(s, i, depth - 1)
        return ("tag", (n, v)), i
    if major == 7:
        if info in (20, 21, 22):
            return (("null", None) if info == 22 else ("bool", info == 21)), i
        if info in (25, 26, 27):
            return ("num", struct.unpack({25: ">e", 26: ">f", 27: ">d"}[info], d)[0]), i
        if info == 24 and n < 32:
            raise Bad
        return ("simple", n), i
    if depth <= 1 or n >= 2**63:
        raise Bad
    out, count = [], n * (major - 3)
    while info == 31 or len(out) < count:
        v, i = cbor_read(s, i, depth - 1, info == 31 and (major == 4 or len(out) % 2 == 0))
        if v is None:
            break
        out.append(v)
    return ("list", out) if major == 4 else ("map", list(zip(out[::2], out[1::2]))), i


def packed(rnd, write, read, tags):
    import json
    from yaml_test import value

    def shortest(forms):
        return forms[0]

    def check(b):
        try:
            v, end = read(b, 0)
            if end != len(b):
                raise Bad
        except (Bad, RecursionError):
            same("parse", b, "", lambda got: got.startswith("error "))
            return
        again = write(v, shortest, True) if tags and len(b) < 40 else write(v, shortest)
        same("parse", b, "", packed_show(v) + " " + again.hex())
    for n in range(15000):
        v = packed_value(rnd, 3, tags)
        b = write(v, shortest if n % 3 else rnd.choice)
        check(b)
        if len(b) < 400:
            bad = bytearray(b)
            for _ in range(rnd.randrange(1, 3)):
                at = rnd.randrange(len(bad) + 1)
                bad[at:at + rnd.randrange(2)] = rnd.randbytes(rnd.randrange(2))
            check(bytes(bad))
            check(b[:rnd.randrange(len(b) + 1)])
    for _ in range(20000):
        check(rnd.randbytes(rnd.randrange(1, 12)))
    for _ in range(3000):
        v = value(rnd, 4)
        same("json", json.dumps(v), "", lambda got, v=v: json.loads(got) == v)


def msgpack(rnd):
    packed(rnd, msgpack_write, msgpack_read, False)


def cbor(rnd):
    # From appendix A of RFC 8949.
    for hex, text in (("1b000000e8d4a51000", "1000000000000"), ("3bffffffffffffffff", "B-ffffffffffffffff"), ("f90001", "f3e70000000000000"), ("f9c400", "fc010000000000000"),
                      ("fa7f7fffff", "f47efffffe0000000"), ("c249010000000000000000", "g2:b010000000000000000"), ("5f42010243030405ff", "b0102030405"),
                      ("9f018202039f0405ffff", "[1,[2,3,],[4,5,],]"), ("bf6346756ef563416d7421ff", "{t46756e:true,t416d74:-2,}"), ("f8ff", "s255"), ("7f657374726561646d696e67ff", "t73747265616d696e67"),
                      ("7f61c361a4ff", "error"), ("7f62c3a4ff", "tc3a4")):
        same("parse", bytes.fromhex(hex), "", lambda got, text=text: got.split(" ")[0] == text)
    packed(rnd, cbor_write, cbor_read, True)


# ----- std/protobuf.vow -----

PROTO = {"proto3": """syntax = "proto3"; // a comment
package a.b;
import "google/protobuf/timestamp.proto";
option java_package = "x;y";
/* message No { */
message All {
  repeated One items = 9;
}
message One {
  double f1 = 1; float f2 = 2; int64 f3 = 3; uint64 f4 = 4; int32 f5 = 5; fixed64 f6 = 6; fixed32 f7 = 7; bool f8 = 8; string f9 = 9;
  bytes f12 = 12; uint32 f13 = 13; Color f14 = 14; sfixed32 f15 = 15; sfixed64 f16 = 16; sint32 f17 = 17; sint64 f18 = 18;
  message Inner { int32 x = 1; repeated Inner more = 2; One one = 3; enum Color { NO = 0; YES = 1; } Color color = 0x4; }
  Inner inner = 200;
  repeated double r1 = 101; repeated float r2 = 102; repeated int64 r3 = 103; repeated uint32 r13 = 113; repeated bool r8 = 108; repeated string r9 = 109; repeated bytes r12 = 112;
  repeated .a.b.Color r14 = 114; repeated sfixed32 r15 = 115; repeated sint64 r18 = 118 [packed = false]; repeated a.b.One.Inner r11 = 111; repeated fixed64 r6 = 106 [deprecated = true, packed=true];
  map<string, int32> m1 = 301; map<int64, string> m2 = 302; map<bool, Inner> m3 = 303; map<uint32, Color> m4 = 304; map<sint32, double> m5 = 305;
  oneof choice { int32 c1 = 41; string c2 = 42; Inner c3 = 43; Color c4 = 44; }
  oneof other { bool d1 = 51; double d2 = 52; }
  optional int32 o1 = 61; optional string o2 = 62; optional Color o3 = 63;
  google.protobuf.Timestamp t = 71;
  reserved 1000 to 1100, 2000; reserved "old";
}
enum Color { option allow_alias = true; RED = 0; GREEN = 1; ALSO_GREEN = 1; BLUE = -5; LAST = 2147483647; }
service S { rpc Go (One) returns (stream One) { option deprecated = false; } }
""", "proto2": """package a.b;
message All { repeated One items = 9; }
message One {
  optional double f1 = 1; optional float f2 = 2 [default = -1.5e2]; optional int64 f3 = 3 [default = -7]; optional uint64 f4 = 4; optional bool f8 = 8 [default = true];
  optional string f9 = 9 [default = "a\\n\\x41\\102\\"b"]; optional Color f14 = 14 [default = BLUE]; optional Color g14 = 15; required int32 q = 16;
  message Inner { required string s = 1; optional int32 x = 2; }
  optional Inner inner = 17; repeated Inner r11 = 18; repeated int32 r5 = 19; repeated int32 p5 = 20 [packed = true]; extensions 100 to max;
  oneof choice { string c1 = 21; Inner c2 = 22; }
}
enum Color { RED = 1; BLUE = 2; }
"""}
DEFAULTS = {"f2": -150.0, "f3": -7, "f8": True, "f9": 'a\nAB"b', "f14": "BLUE"}


def proto_fields(rnd, version):
    """The fields of `One` in the order of their numbers: name -> a function that gives a value, or none."""
    near = [0, 1, 127, 128, 300, 2**31 - 1]
    ints = {bits: (lambda bits=bits: rnd.choice(near + [-1, -128, -2**31] + ([2**63 - 1, -2**63, 2**40] if bits == 64 else []))) for bits in (32, 64)}
    unsigned = {32: lambda: rnd.choice(near + [2**32 - 1]), 64: lambda: rnd.choice(near + [2**63 - 1, 2**63, 2**64 - 1])}
    double = lambda: rnd.choice([0.0, 1.5, -0.1, 1e300, 5e-324, 123456789.125])
    single = lambda: struct.unpack(">f", struct.pack(">f", rnd.choice([0.0, 0.1, -1.5, 3e38, 1e-45, 16777217.0])))[0]
    string = lambda: rnd.choice(["", "a", "\u00e4\U0001f600", 'q"\\\n', "x" * 200])
    data = lambda: rnd.choice(["", "\x00\x01", "abc"])
    flag = lambda: rnd.random() < 0.5
    color = lambda: rnd.choice(["RED", "GREEN", "BLUE", "LAST", 7]) if version == "proto3" else rnd.choice(["RED", "BLUE"])

    def inner(depth=1):
        if version == "proto2":
            out = {"s": string(), "x": ints[32]()}
            return out if flag() else {"s": out["s"]}
        return {"x": ints[32](), "more": [inner(depth - 1) for _ in range(rnd.randrange(3))] if depth else [], "color": rnd.choice(["NO", "YES"])}
    if version == "proto2":
        return {"f1": double, "f2": single, "f3": ints[64], "f4": unsigned[64], "f8": flag, "f9": string, "f14": color, "g14": color, "q": ints[32], "inner": inner, "r11": [inner], "r5": [ints[32]],
                "p5": [ints[32]], "c1": string, "c2": inner}
    return {"f1": double, "f2": single, "f3": ints[64], "f4": unsigned[64], "f5": ints[32], "f6": unsigned[64], "f7": unsigned[32], "f8": flag, "f9": string, "f12": data, "f13": unsigned[32], "f14": color,
            "f15": ints[32], "f16": ints[64], "f17": ints[32], "f18": ints[64], "c1": ints[32], "c2": string, "c3": inner, "c4": color, "d1": flag, "d2": double, "o1": ints[32], "o2": string, "o3": color,
            "t": lambda: {"seconds": ints[64](), "nanos": ints[32]()}, "r1": [double], "r2": [single], "r3": [ints[64]], "r6": [unsigned[64]], "r8": [flag], "r9": [string], "r11": [inner], "r12": [data],
            "r13": [unsigned[32]], "r14": [color], "r15": [ints[32]], "r18": [ints[64]], "inner": inner, "m1": (string, ints[32]), "m2": (ints[64], string), "m3": (flag, inner),
            "m4": (unsigned[32], color), "m5": (ints[32], double)}


def proto_text(v, name):
    """The text format of `protoc`."""
    if isinstance(v, dict):
        return f"{name} {{ " + " ".join(proto_text(x, k) for k, x in v.items()) + " }"
    if isinstance(v, list):
        return " ".join(proto_text(x, name) for x in v)
    if isinstance(v, bool):
        return f"{name}: {str(v).lower()}"
    if isinstance(v, str) and not (name in ("key", "value") or v in ("RED", "GREEN", "BLUE", "LAST", "NO", "YES")):
        return f'{name}: "' + "".join(f"\\{b:03o}" for b in v.encode()) + '"'
    return f"{name}: {v!r}" if not isinstance(v, str) else f"{name}: {v}"


def protobuf(rnd):
    import json
    import tempfile
    need("protoc")

    def quoted(s):
        return '"' + "".join(f"\\{b:03o}" for b in s.encode()) + '"'

    def big(v):
        """Whole numbers beyond `i64` are strings of digits."""
        if isinstance(v, dict):
            return {k: big(x) for k, x in v.items()}
        if isinstance(v, list):
            return [big(x) for x in v]
        return str(v) if isinstance(v, int) and v >= 2**63 else v
    with tempfile.TemporaryDirectory() as dir:
        def protoc(args, data):
            return subprocess.run(["protoc", *args, "in.proto"], input=data, capture_output=True, cwd=dir, timeout=60)
        for version, file in PROTO.items():
            with open(os.path.join(dir, "in.proto"), "w", encoding="utf-8") as f:
                f.write(file)
            messages, texts = [], []
            for n in range(1500):
                v, text = {}, []
                chosen = {rnd.choice(["c1", "c2", "c3", "c4"]), rnd.choice(["d1", "d2"])} if rnd.random() < 0.6 else set()
                for name, make in proto_fields(rnd, version).items():
                    if (name[0] in "cd" and name not in chosen) or (name != "q" and rnd.random() < (0.1 if name in chosen else 0.6)):
                        continue
                    if isinstance(make, list):
                        v[name] = [make[0]() for _ in range(rnd.choice([0, 1, 2, 5]))]
                        text.append(proto_text(v[name], name))
                    elif isinstance(make, tuple):
                        v[name] = {}
                        # In the order in which protoc writes them.
                        for key in sorted({make[0]() for _ in range(3)}):
                            x = make[1]()
                            v[name][str(key).lower() if isinstance(key, bool) else str(key)] = x
                            text.append(f"{name} {{ key: {quoted(key) if isinstance(key, str) else str(key).lower()} " + (f"value: {quoted(x)}" if name == "m2" else proto_text(x, "value")) + " }")
                    else:
                        v[name] = make()
                        text.append(proto_text(v[name], name))
                messages.append(v)
                texts.append("items { " + " ".join(text) + " }")
            run = protoc(["--encode=a.b.All", "--deterministic_output"], "\n".join(texts).encode())
            assert run.returncode == 0, run.stderr[:2000]
            # Each message is a field: 0x4a, its length, its bytes.
            data, i, parts = run.stdout, 0, []
            while i < len(data):
                n = shift = 0
                i += 1
                while True:
                    n |= (data[i] & 127) << shift
                    shift, i = shift + 7, i + 1
                    if data[i - 1] < 128:
                        break
                parts.append(data[i:i + n])
                i += n
            assert len(parts) == len(messages)

            def full(v):
                """What decoding gives: also the fields that are missing."""
                out = dict(v)
                for name, make in proto_fields(rnd, version).items():
                    if name in out or name[0] in "cdo" or name in ("inner", "t"):
                        continue
                    if isinstance(make, list):
                        out[name] = []
                    elif isinstance(make, tuple):
                        out[name] = {}
                    elif version == "proto2":
                        if name in DEFAULTS:
                            out[name] = DEFAULTS[name]
                    else:
                        out[name] = "" if name in ("f9", "f12") else "RED" if name == "f14" else False if name == "f8" else 0
                return out
            for v, b in zip(messages, parts):
                same("encode", json.dumps(big(v)), "a.b.One\n" + file, b.hex())
                same("decode", b, "a.b.One\n" + file, lambda got, want=big(full(v)): not got.startswith("error") and json.loads(got) == want)
            # Damaged messages: what `protoc` reads is read, and what it refuses is refused.
            small = [p for p in parts if len(p) < 200]
            for _ in range(150):
                bad = bytearray(rnd.choice(small))
                for _ in range(rnd.randrange(1, 3)):
                    at = rnd.randrange(len(bad) + 1)
                    bad[at:at + rnd.randrange(3)] = rnd.randbytes(rnd.randrange(3))
                good = protoc(["--decode=a.b.One"], bytes(bad)).returncode == 0
                # `protoc` only warns when a required field is missing, and cuts the number of a field to 32 bits, which is an error here.
                wide = re.search(rb"[\x80-\xff]{4}[\x10-\xff]", bytes(bad))
                same("decode", bytes(bad), "a.b.One\n" + file, lambda got, good=good, wide=wide: got.endswith("is missing") or (wide and got.startswith("error byte")) or got.startswith("error") != good)
            for _ in range(5000):
                same("decode", rnd.randbytes(rnd.randrange(30)), "a.b.One\n" + file, lambda got: True)
    for v, why in (({"f5": 2**31}, ".f5: this number is too large for its kind"), ({"f5": "x"}, ".f5: a whole number is expected"), ({"c1": 1, "c2": ""}, ".c2: another field of its `oneof` has a value, too"),
                   ({"x": 1}, ".x: the message has no such field"), ({"r3": [1, None]}, ".r3[1]: a whole number is expected"), ({"m1": {"a": True}}, ".m1.a: a whole number is expected"),
                   ({"inner": {"more": [{"x": []}]}}, ".inner.more[0].x: a whole number is expected"), ({"f14": "NONE"}, ".f14: the enum has no value `NONE`"),
                   ({"f4": -1}, ".f4: a whole number that is not negative is expected")):
        same("encode", json.dumps(v), "a.b.One\n" + PROTO["proto3"], "error " + why)
    same("encode", "{}", "a.b.One\n" + PROTO["proto2"], "error .q: is missing")
    # Files with something missing or added, which have to give an answer.
    for _ in range(3000):
        file = PROTO[rnd.choice(["proto3", "proto2"])]
        i = rnd.randrange(len(file))
        same("encode", "{}", "a.b.One\n" + file[:i] + rnd.choice(["", "{", "}", ";", '"', "message", "/*", "<", "1", "="]) + file[i + rnd.randrange(4):], lambda got: True)


# ----- std/xml.vow -----

def xml_read(data, full=False):
    """What expat makes of a document, as crates/cli/tests/std/peer/xml.vow shows it, or None."""
    from xml.parsers import expat
    parser = expat.ParserCreate(namespace_separator="}" if full else None)
    parser.buffer_text = True
    stack = [[]]

    def name(s):
        s = "{" + s if full and "}" in s else s
        return s.encode().hex()

    def start(tag, attributes):
        stack[-1].append("e" + name(tag) + "".join(f",{name(k)}={v.encode().hex()}" for k, v in zip(attributes[::2], attributes[1::2])) + "[")
        stack.append([])

    def end(_):
        inner = "".join(stack.pop())
        stack[-1][-1] += inner + "]"

    def text(s):
        if stack[-1] and stack[-1][-1][0] == "t":
            stack[-1][-1] = stack[-1][-1][:-1] + s.encode().hex() + ";"
        else:
            stack[-1].append("t" + s.encode().hex() + ";")
    parser.ordered_attributes = True
    parser.StartElementHandler, parser.EndElementHandler, parser.CharacterDataHandler = start, end, text
    parser.CommentHandler = lambda s: stack[-1].append("c" + s.encode().hex() + ";")
    parser.ProcessingInstructionHandler = lambda t, s: stack[-1].append("i" + t.encode().hex() + "," + s.encode().hex() + ";")
    try:
        parser.Parse(data, True)
    except (expat.ExpatError, LookupError):
        return None
    # Outside of the root there are only comments and instructions.
    return "".join(x for x in stack[0] if x[0] == "e")


def xml(rnd):
    import xml.etree.ElementTree as tree
    names = ["a", "b", "item", "x-1", "_y", "p:a", "q:b", "p:b", "é", "名", "a.b", "xml:a", "A"]
    texts = ["", "x", " ", "\n", "\t", "\r\n", "\r", "tea & <milk>", "]]", "]", ">", "é", "😀", "\"", "'", "--", "a b  c", "\u0085", "\u2028"]

    types = [x.encode() for x in ["<!DOCTYPE a>", '<!DOCTYPE a SYSTEM "a>b.dtd">', "<!DOCTYPE a [\n<!-- ]> ' -->\n<!ELEMENT a ANY>\n<?go ]>?>]>", '<!DOCTYPE a PUBLIC "-//x" "b">', "<!DOCTYPE a><!DOCTYPE a>"]]

    def said(s, quote=""):
        out = ""
        for c in s:
            n = ord(c)
            if c in "&<" or c == quote or (c == ">" and rnd.random() < .7) or rnd.random() < .05:
                known = {"&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&apos;"}.get(c)
                out += known if known and rnd.random() < .6 else rnd.choice([f"&#{n};", f"&#x{n:x};", f"&#x{n:04X};"])
            else:
                out += c
        return out

    def words():
        return "".join(rnd.choice(texts) for _ in range(rnd.randrange(4)))

    def blank(least=0):
        return "".join(rnd.choice(" \n\t\r") if rnd.random() < .3 else " " for _ in range(rnd.choice([least, least, least, least + 1])))

    def other():
        s = words()
        return rnd.choice([lambda: "<!--" + s.replace("-", "") + "-->", lambda: "<?go" + (" " + s.replace("?", "") if s else "") + "?>"])()

    def element(depth):
        tag = rnd.choice(names)
        out = "<" + tag
        if rnd.random() < .25:
            out += blank(1) + rnd.choice(['xmlns:p="urn:p"', "xmlns:q='urn:q'", 'xmlns="urn:all"', 'xmlns=""', 'xmlns:p="urn:q"', 'xmlns:q="urn:q" xmlns:p="urn:q"'])
        for k in rnd.sample(names, rnd.choice([0, 0, 1, 2, 3])):
            quote = rnd.choice("\"'")
            out += blank(1) + k + blank() + "=" + blank() + quote + said(words(), quote) + quote
        if rnd.random() < .2:
            return out + blank() + "/>"
        out += blank() + ">"
        for _ in range(rnd.choice([0, 1, 1, 2, 3, 4]) if depth < 5 else 0):
            kind = rnd.random()
            if kind < .45:
                out += element(depth + 1)
            elif kind < .8:
                out += said(words()).replace("]]>", "]]&gt;")
            elif kind < .9:
                out += "<![CDATA[" + words().replace("]]>", "") + "]]>"
            else:
                out += other()
        return out + "</" + tag + blank() + ">"

    def document():
        out = rnd.choice(["", "", "\ufeff"])
        if rnd.random() < .3:
            out += "<?xml" + blank(1) + rnd.choice(['version="1.0"', "version='1.0'", 'version = "1.0" encoding="UTF-8"', 'version="1.0" encoding="utf-8" standalone="yes"', 'version="1.0" standalone="no"',
                                                    'encoding="UTF-8"', 'version="1.0" standalone="maybe"', 'version="1.0" standalone="yes" encoding="UTF-8"', 'version="1.0" x="1"', "version='1.0' encoding='latin1'"]) + blank() + "?>"
        if rnd.random() < .3:
            out += blank() + rnd.choice(types).decode()
        out += blank() + (other() if rnd.random() < .1 else "") + element(0) + blank() + (other() if rnd.random() < .1 else "")
        return out.encode()

    def ask(data):
        # A DOCTYPE is only read over here, and only UTF-8 is read.
        spoiled = any(b"DOCTYPE" in x for x in re.split(b"|".join(map(re.escape, types)), data))
        # And expat is older than the rule by which `go\U0001f600` is a name.
        if spoiled or re.search(rb"<\?(?!go[\s?]|xml\s+version)|encoding=(?!['\"](?:utf-8|latin1)['\"])", data, re.I):
            return None
        if b"'latin1'" in data:
            return same("read", data, "", lambda answer: answer.startswith("no"))
        whole, full = xml_read(data), xml_read(data, True)
        no = lambda answer: answer.startswith("no")
        # Refused here on purpose: a version such as `1.`, and unknown entities, which expat leaves out if a DTD elsewhere might have them.
        odd = b"<!DOCTYPE" in data or re.search(rb"version\s*=\s*['\"](?!1\.\d+['\"])", data)
        if whole is not None and odd:
            same("read", data, "", lambda answer: answer == whole or "known entity" in answer or "`<?xml`" in answer)
            return None
        same("read", data, "", no if whole is None else whole)
        same("full", data, "", no if full is None else full)
        return whole
    pieces = [b"<", b">", b"&", b"/", b"]]>", b"--", b"-->", b"<!--", b"<![CDATA[", b"?>", b"<?", b"<a>", b"</a>", b"'", b'"', b"=", b" ", b"\x00", b"\x01", b"\xff", b"\xc3", b"\xef\xbf\xbf", b"&#0;", b"&#xD800;", b"&#1114112;", b"&#;", b"&#x;", b"&x;", b"&lt", b":", b"xmlns:p=''", b"x", b"<?xml version='1.0'?>", b"\x7f"]
    for _ in range(12000):
        data = document()
        whole = ask(data)
        if whole is not None:
            same("again", data, "", whole)

            def pretty(answer, whole=whole):
                text = bytes.fromhex(answer)
                if not text:
                    return False

                def bare(x):
                    inner = [y for y in x if isinstance(y.tag, str)]
                    text = "".join(x.itertext())
                    mixed = any(t and t.strip(" \n") for t in [x.text] + [y.tail for y in x])
                    return x.tag, x.attrib, [bare(y) for y in inner], text if mixed else "" if inner else text.strip(" \n")
                return bare(tree.fromstring(text)) == bare(tree.fromstring(data_of[whole]))
            data_of[whole] = data
            if xml_read(data, True) is not None:
                same("pretty", data, "", pretty)
        for _ in range(3):
            at = rnd.randrange(len(data) + 1)
            ask(data[:at] + (rnd.choice(pieces) if rnd.random() < .7 else b"") + data[at + rnd.choice([0, 0, 1, 1, 5]):])
    deep = lambda n: b"<a>" * n + b"</a>" * n
    same("read", deep(256), "", xml_read(deep(256)))
    same("read", deep(257), "", lambda answer: "levels" in answer)
    book = '<shop><book id="1"><title>Tea</title></book><book id="2"><title>Milk <b>and</b> more</title><year>1999</year></book></shop>'
    for path, want in [("book/title", "Tea"), ("book/year", "1999"), ("*/year", "1999"), ("book/@id", "1"), ("book/none", "none"), ("title", "none"), ("book/title/b", "and"), ("", "TeaMilk and more1999"), ("@id", "none")]:
        same("first", book, path, want)


data_of = {}


# ----- std/jwt.vow -----

def jwt(rnd):
    import base64
    import hashlib
    import hmac
    import json
    need("PyJWT with cryptography")
    import jwt as py
    from cryptography.hazmat.primitives import serialization as ser
    from cryptography.hazmat.primitives.asymmetric import ec, rsa
    part = lambda x: base64.urlsafe_b64encode(x if isinstance(x, bytes) else json.dumps(x).encode()).rstrip(b"=").decode()
    now = 1_800_000_000

    def pair(key):
        kinds = [ser.PrivateFormat.PKCS8, ser.PrivateFormat.TraditionalOpenSSL]
        private = [key.private_bytes(ser.Encoding.PEM, k, ser.NoEncryption()).decode() for k in kinds]
        public = [key.public_key().public_bytes(ser.Encoding.PEM, ser.PublicFormat.SubjectPublicKeyInfo).decode()]
        if isinstance(key, rsa.RSAPrivateKey):
            public.append(key.public_key().public_bytes(ser.Encoding.PEM, ser.PublicFormat.PKCS1).decode())
        return private, public
    rs, rs2, p256, other, p384 = (pair(k) for k in (rsa.generate_private_key(65537, 2048), rsa.generate_private_key(65537, 3072), ec.generate_private_key(ec.SECP256R1()),
                                                    ec.generate_private_key(ec.SECP256R1()), ec.generate_private_key(ec.SECP384R1())))
    secrets = {n: "".join(rnd.choice("abcdefgh\u00e9 \n") for _ in range(k)) for n, k in (("HS256", 40), ("HS384", 60), ("HS512", 140))}
    keys = {**{a: ([s], [s]) for a, s in secrets.items()}, "RS256": rs, "RS384": rs2, "RS512": rs, "PS256": rs, "PS384": rs, "PS512": rs2, "ES256": p256, "ES384": p384}

    # Python reads a key once: that takes it most of the time.
    loaded = {}
    for private, public in (rs, rs2, p256, other, p384):
        loaded.update({x: ser.load_pem_private_key(x.encode(), None) for x in private})
        loaded.update({x: ser.load_pem_public_key(x.encode()) for x in public})

    def known(key):
        return loaded.get(key, key)

    def written(kind, public):
        """The key as JSON. PyJWT 2.7 leaves out the zeros a coordinate begins with; RFC 7518, 6.2.1.2 wants all of its bytes."""
        jwk = json.loads(kind.to_jwk(public))
        jwk.pop("key_ops", None)
        if jwk["kty"] == "EC":
            n, size = public.public_numbers(), public.curve.key_size // 8
            jwk |= {"x": part(n.x.to_bytes(size, "big")), "y": part(n.y.to_bytes(size, "big"))}
        return jwk

    def claims():
        c = {}
        for name in ("exp", "nbf", "iat"):
            if rnd.random() < .5:
                c[name] = now + rnd.choice([-100, -11, -10, -9, -1, 0, 1, 9, 10, 11, 100, 100, 1000])
        if rnd.random() < .5:
            c["iss"] = rnd.choice(["me", "you"])
        if rnd.random() < .5:
            c["aud"] = rnd.choice(["app", "web", ["app", "x"], ["y"], []])
        c["sub"] = rnd.choice(["1", "é", "\"x\""])
        return c

    def judged(token, key, alg, leeway, issuer, audience, endless):
        """What PyJWT says at the time `now`."""
        real = py.api_jwt.datetime

        class fixed(datetime.datetime):
            @classmethod
            def now(cls, tz=None):
                return datetime.datetime.fromtimestamp(now, tz)
        py.api_jwt.datetime = fixed
        try:
            return py.decode(token, known(key), algorithms=[alg], leeway=leeway, issuer=issuer, audience=audience, options={"require": [] if endless else ["exp"]})
        except (py.PyJWTError, TypeError):
            return None
        finally:
            py.api_jwt.datetime = real

    def is_no(answer):
        return answer.startswith("no")

    def ask(token, alg, key, leeway=0, issuer=None, audience=None):
        endless = rnd.random() < .7
        want = judged(token, key, alg, leeway, issuer, audience, endless)
        # PyJWT reads over characters that are not base64url and bits that should be 0, and takes an empty list of those it is for as none.
        parts = token.split(".")
        exact = all(re.fullmatch(r"[\w-]*", x, re.A) and part(base64.urlsafe_b64decode(x + "===")) == x for x in parts if len(x) % 4 != 1)
        if not exact or want and want.get("aud") == [] and audience is None:
            want = None
        same("verify", token, f"{alg} {now} {leeway} {issuer or '-'} {audience or '-'}{' endless' if endless else ''}\n{key}", is_no if want is None else (lambda answer: not is_no(answer) and json.loads(answer) == want))

    def checks(alg, key, want):
        def right(token):
            if is_no(token):
                return False
            return py.decode(token, known(key), algorithms=[alg], options={"verify_exp": False, "verify_nbf": False, "verify_iat": False, "verify_aud": False}) == want
        return right
    for alg, (private, public) in keys.items():
        for i in range(40 if alg[0] != "H" else 400):
            c, key, check = claims(), rnd.choice(private), rnd.choice(public)
            token = py.encode(c, known(key), algorithm=alg)
            text = json.dumps(c, separators=(",", ":"), ensure_ascii=False)
            if alg[0] == "H":
                same("sign", text, f"{alg}\n{key}", checks(alg, key, c))
            elif i < 6:
                same("sign", text, f"{alg}\n{key}", checks(alg, check, c))
            ask(token, alg, check, rnd.choice([0, 0, 10]), rnd.choice([None, "me", "you"]), rnd.choice([None, "app", "web"]))
            # One character changed, a part missing, or two tokens mixed.
            at = rnd.randrange(len(token))
            for bad in (token[:at] + rnd.choice("AbZ9-_.=+/ ") + token[at + 1:], token[:at], token.rsplit(".", 1)[0] + ".", token + rnd.choice(["A", "=", "."])):
                ask(bad, alg, check)
            if i < 5:
                ask(token, alg, private[0] if alg[0] == "H" else {"R": rs2, "P": rs2, "E": other}[alg[0]][1][0] if (alg, private) != ("x", 0) else check)
    # An algorithm that is not the key's: none at all, or a public key used as a secret.
    for head in ({"alg": "none"}, {"alg": "None", "typ": "JWT"}, {"alg": "HS256"}, {}, {"alg": ["RS256"]}, {"alg": "RS256", "crit": ["x"], "x": 1}, []):
        body = part(head) + "." + part({"sub": "1"})
        for alg in ("RS256", "ES256", "HS256"):
            key = keys[alg][1][0]
            for sig in (b"", hmac.new(keys["RS256"][1][0].encode(), body.encode(), hashlib.sha256).digest()):
                same("verify", body + "." + part(sig), f"{alg} {now} 0 - - endless\n{key}", is_no)
    good = py.encode({"sub": "1"}, rs[0][0], algorithm="RS256")
    for body in (b"[]", b"1", b"", b"{", b"{}x", b"\xff"):
        s = part({"alg": "HS256"}) + "." + part(body)
        same("verify", s + "." + part(hmac.new(secrets["HS256"].encode(), s.encode(), hashlib.sha256).digest()), f"HS256 {now} 0 - - endless\n{secrets['HS256']}", is_no)
    for claim in ({"exp": "2030"}, {"exp": None}, {"nbf": "x"}, {"exp": True}, {"aud": 1}, {"exp": now}, {"nbf": now + 1}):
        ask(py.encode(claim, secrets["HS256"], algorithm="HS256") if "exp" not in claim or isinstance(claim["exp"], int) else py.api_jws.encode(json.dumps(claim).encode(), secrets["HS256"], "HS256"), "HS256", secrets["HS256"])
    for alg, key in (("RS256", ""), ("RS256", p256[0][0]), ("ES256", rs[1][0]), ("ES256", p384[1][0]), ("ES384", p256[0][0]), ("HS256", "short"), ("HS512", "x" * 63), ("RS256", rs[1][0].replace("A", "B", 3)), ("RS256", rs[0][0][:300])):
        same("verify", good, f"{alg} {now} 0 - - endless\n{key}", is_no)
    # A set of keys: each token finds its own.
    jwks, tokens = [{"kty": "OKP", "kid": "odd"}, 5], []
    for kid, alg in (("a", "RS256"), ("b", "ES256"), ("c", "ES384"), ("d", "PS384")):
        kind = {"R": py.algorithms.RSAAlgorithm, "P": py.algorithms.RSAAlgorithm, "E": py.algorithms.ECAlgorithm}[alg[0]]
        public = ser.load_pem_public_key(keys[alg][1][0].encode())
        jwks.append(written(kind, public) | {"kid": kid} | ({} if alg == "RS256" else {"alg": alg}))
        tokens.append((kid, alg, keys[alg][0][0]))
    file = json.dumps({"keys": jwks})
    for kid, alg, key in tokens:
        for named in ("a", "b", "c", "d", "x", None):
            token = py.encode({"sub": kid}, known(key), algorithm=alg, headers={"kid": named} if named else {})
            same("set", token, f"- {now} 0 - - endless\n{file}", '{"sub":"' + kid + '"}' if named == kid else is_no)
    # Keys that are for something else, or whose curve is not that of the algorithm.
    es = written(py.algorithms.ECAlgorithm, ser.load_pem_public_key(p256[1][0].encode()))
    token = py.encode({"sub": "1"}, known(p256[0][0]), algorithm="ES256")
    for more, right in (({}, True), ({"use": "sig"}, True), ({"use": "enc"}, False), ({"use": 1}, False), ({"key_ops": ["verify"]}, True), ({"key_ops": ["sign", "verify"]}, True), ({"key_ops": ["sign"]}, False), ({"key_ops": []}, False),
                        ({"key_ops": "verify"}, False), ({"alg": "ES256"}, True), ({"alg": "ES256", "crv": "P-384"}, False), ({"alg": "ES256", "crv": "secp256k1"}, False), ({"alg": "ES384"}, False), ({"alg": "RS256"}, False)):
        same("set", token, f"- {now} 0 - - endless\n" + json.dumps({"keys": [es | more]}), '{"sub":"1"}' if right else "no: no key fits the token")
    same("set", good, f"- {now} 0 - - endless\n{{}}", "no: no key fits the token")
    # A coordinate that begins with a zero, as one in 256 does, has all of its bytes.
    key = next(k for k in (ec.generate_private_key(ec.SECP256R1()) for _ in iter(int, 1)) if k.public_key().public_numbers().x >> 248 == 0)
    es, token = written(py.algorithms.ECAlgorithm, key.public_key()), py.encode({"sub": "1"}, key, algorithm="ES256")
    short = es | {"x": part(base64.urlsafe_b64decode(es["x"] + "=").lstrip(b"\0"))}
    for jwk, want in ((es, '{"sub":"1"}'), (short, "no: no key fits the token")):
        same("set", token, f"- {now} 0 - - endless\n" + json.dumps({"keys": [jwk]}), want)


# ----- std/matrix.vow -----

def matrix(rnd):
    from fractions import Fraction as F

    def product(a, b):
        return [[sum((x * b[k][j] for k, x in enumerate(row)), F(0)) for j in range(len(b[0]) if b else 0)] for row in a]

    def solved(a, b):
        """Exactly: x with a x == b and the determinant, or None and 0."""
        n, a, det = len(a), [list(map(F, x)) + list(map(F, y)) for x, y in zip(a, b)], F(1)
        for c in range(n):
            p = next((r for r in range(c, n) if a[r][c]), None)
            if p is None:
                return None, 0
            if p != c:
                a[c], a[p], det = a[p], a[c], -det
            det *= a[c][c]
            a[c] = [x / a[c][c] for x in a[c]]
            for r in range(n):
                if r != c and a[r][c]:
                    a[r] = [x - a[r][c] * y for x, y in zip(a[r], a[c])]
        return [row[n:] for row in a], det

    def read(answer, h, w):
        x = [float(y) for y in answer.split()]
        return [x[r * w:(r + 1) * w] for r in range(h)] if len(x) == h * w else None

    def near(want, size, least=1e-9):
        """Whether the answer is `want` but for so much of the largest number in it, or of `size`."""
        h, w = len(want), len(want[0]) if want else 0
        most = max([size] + [abs(float(x)) for row in want for x in row])

        def check(answer):
            got = read(answer, h, w)
            return got is not None and all(abs(x - float(y)) <= least * most for a, b in zip(got, want) for x, y in zip(a, b))
        return check

    def said(h, n, w, *parts):
        return f"{h} {n} {w} " + " ".join(repr(float(x)) for m in parts for row in m for x in row)
    number = lambda: rnd.choice([0, 1, -1, rnd.randrange(-9, 10), rnd.randrange(-9, 10), rnd.randrange(-999, 1000) / 8])
    table = lambda h, w: [[number() for _ in range(w)] for _ in range(h)]
    turned = lambda a, w: [[row[c] for row in a] for c in range(w)]
    for i in range(1500):
        h, n, w = (rnd.choice([1, 1, 2, 3, 4, 5, 8, 9]) for _ in range(3))
        a, b = table(h, n), table(n, w)
        same("mul", said(h, n, w, a, b), "", near(product([[F(x) for x in r] for r in a], [[F(x) for x in r] for r in b]), 0, 1e-14))
        same("across", said(h, n, w, a), "", near(turned(a, n), 0, 0))
        q = table(n, n)
        x, det = solved(q, b)
        one, _ = solved(q, [[int(r == c) for c in range(n)] for r in range(n)])
        biggest = 1.0
        for row in q:
            biggest *= max(1.0, sum(float(x) ** 2 for x in row) ** .5)
        same("det", said(n, n, 0, q), "", near([[det]], biggest, 1e-14))
        if x is None:
            same("solve", said(n, n, w, q, b), "", lambda answer, n=n, w=w: answer == "none" or read(answer, n, w) is not None or "nan" in answer.lower() or "inf" in answer.lower())
        else:
            # How far a small error in the numbers may be carried.
            by = max(abs(float(v)) for row in one for v in row) * max(abs(v) for row in q for v in row)
            same("solve", said(n, n, w, q, b), "", near(x, 0, 1e-13 * n * n * max(by, 1)))
            same("inverse", said(n, n, 0, q), "", near(one, 0, 1e-13 * n * n * max(by, 1)))
        if n <= h:
            y, t = table(h, w), turned(a, n)
            square = product([[F(v) for v in r] for r in t], [[F(v) for v in r] for r in a])
            x, det = solved(square, product([[F(v) for v in r] for r in t], [[F(v) for v in r] for r in y]))
            if x is None:
                same("fit", said(h, n, w, a, y), "", "none")
            else:
                back, _ = solved(square, [[int(r == c) for c in range(n)] for r in range(n)])
                by = max(abs(float(v)) for row in back for v in row) * max(float(v) for row in square for v in row)
                same("fit", said(h, n, w, a, y), "", near(x, max(abs(v) for row in y for v in row) / max(1e-3, max(abs(v) for row in a for v in row)), 1e-13 * h * n * max(by, 1)))
        s = [[q[r][c] + q[c][r] for c in range(n)] for r in range(n)]
        most = max(1e-300, max(abs(v) for row in s for v in row))

        def eigen(answer, n=n, s=s, most=most):
            x = [float(v) for v in answer.split()]
            if len(x) != n + n * n:
                return False
            values, v = x[:n], [x[n + r * n:n + r * n + n] for r in range(n)]
            for c in range(n):
                for r in range(n):
                    if abs(sum(s[r][k] * v[k][c] for k in range(n)) - values[c] * v[r][c]) > 1e-13 * n * most:
                        return False
                    if abs(sum(v[k][c] * v[k][r] for k in range(n)) - (r == c)) > 1e-13 * n:
                        return False
            return values == sorted(values)
        same("eigen", said(n, n, 0, s), "", eigen)


# ----- std/rational.vow -----

def rational(rnd):
    import math
    from fractions import Fraction as F

    def whole():
        bits = rnd.choice([1, 3, 8, 28, 60, 64, 130, 700])
        return rnd.getrandbits(bits) * rnd.choice([1, -1])

    def fraction():
        kind = rnd.random()
        if kind < .1:
            return F(rnd.randrange(-9, 10), rnd.randrange(1, 10))
        if kind < .5:
            return F(whole(), abs(whole()) or 1)
        # Near the ends of what a float can be, and in the middle between two of them.
        m = rnd.choice([rnd.getrandbits(53) | 1 << 52, rnd.getrandbits(rnd.randrange(1, 54)), (1 << 53) - 1, 1])
        e = rnd.choice([rnd.randrange(-1080, 1025), rnd.randrange(-1080, -1015), rnd.randrange(960, 975), rnd.randrange(-60, 10)])
        x = F(2 * m + rnd.choice([0, 1]), 2) * F(2) ** e
        return (x + rnd.choice([0, 0, F(1, 3) * F(2) ** (e - rnd.choice([1, 20, 200])), -F(2) ** (e - 90)])) * rnd.choice([1, -1])

    def nearest(x):
        try:
            return x.numerator / x.denominator
        except OverflowError:
            return -math.inf if x < 0 else math.inf

    def is_float(x):
        return lambda answer: struct.pack("d", float(answer)) == struct.pack("d", x)
    for _ in range(6000):
        a, b = fraction(), fraction()
        same("text", str(a), "", str(a))
        same("add", str(a), str(b), str(a + b))
        same("sub", str(a), str(b), str(a - b))
        same("mul", str(a), str(b), str(a * b))
        same("div", str(a), str(b), str(a / b) if b else "none")
        same("cmp", str(a), str(rnd.choice([b, a])), lambda answer, a=a, b=b: answer in (str((a > b) - (a < b)), "0"))
        same("cmp", str(a), str(b), str((a > b) - (a < b)))
        x = nearest(a)
        same("float", str(a), "", is_float(x))
        same("back", str(a), "", str(F(x)) if math.isfinite(x) else "none")
        same("floor", str(a), "", str(math.floor(a)))
        same("round", str(a), "", str(round(a)))
        c = F(whole(), abs(whole()) or 1)
        most = rnd.choice([1, 2, 7, 10, 113, 1000, 10**6, 10**18])
        same("limited", str(c), str(most), str(c.limit_denominator(most)))
        small, n = F(rnd.randrange(-20, 20), rnd.randrange(1, 20)), rnd.randrange(-20, 21)
        same("pow", str(small), str(n), str(small ** n) if small or n >= 0 else "none")
    for s, want in {"1.25": "5/4", "-0.50": "-1/2", "1e-3": "1/1000", "2.5E2": "250", "6/4": "3/2", "+6/4": "3/2", "0/5": "0", "-0": "0", "0012/0004": "3", "1/0": "none", "1/-2": "none", "1/": "none", "/2": "none", "1/2/3": "none",
                    "": "none", "a": "none", "1 /2": "none", "1/2.0": "none", "1.5/2": "none", "1/+2": "none"}.items():
        same("text", s, "", want)


# ----- std/stats.vow -----

def stats(rnd):
    import math
    import statistics as st
    from decimal import Decimal as D, localcontext
    from fractions import Fraction as F

    def close(want, bits=3, floor=0.0):
        """The answer is `want` but for the last `bits` bits; `floor` is an error that the sizes of the data make."""
        return lambda answer: want is None and answer == "none" or want is not None and answer != "none" and abs(float(answer) - want) <= abs(want) * 2.0 ** (bits - 53) + floor

    def equal(want):
        return lambda answer: [float(a) for a in answer.split()] == want

    def numbers(n):
        kind = rnd.random()
        if kind < .1:
            return [float(rnd.randrange(3)) for _ in range(n)]
        if kind < .4:
            return [rnd.gauss(0, 1) for _ in range(n)]
        if kind < .6:
            # Far from 0 and close together, where simple formulas lose everything.
            at = rnd.choice([1e6, -1e9, 1e12])
            return [at + rnd.random() for _ in range(n)]
        if kind < .8:
            return [rnd.uniform(-1, 1) * 10.0 ** rnd.randrange(-9, 9) for _ in range(n)]
        return [float(rnd.randrange(-1000, 1000)) for _ in range(n)]

    def text(*series):
        return " ".join(map(repr, [len(series[0])] + [x for v in series for x in v]))
    for _ in range(2500):
        n = rnd.choice([1, 2, 3, 4, 5, rnd.randrange(1, 200)])
        x, y = numbers(n), numbers(n)
        if rnd.random() < .3:
            y = [2 * a - 1 + rnd.random() for a in x]
        fx, fy = [F(a) for a in x], [F(b) for b in y]
        mx, my = sum(fx) / n, sum(fy) / n
        xx, yy, xy = sum((a - mx) ** 2 for a in fx), sum((b - my) ** 2 for b in fy), sum((a - mx) * (b - my) for a, b in zip(fx, fy))
        # What a sum of products loses is small against the products, not against a sum in which they cancel.
        size = math.sqrt(xx * yy)
        # Each x - mean is off by half of its last bit, and so is the mean.
        lost = 2.0 ** -51
        same("sum", text(x, y), "", close(float(sum(fx)), 1, float(sum(map(abs, fx))) * n * 2.0 ** -100))
        same("mean", text(x, y), "", close(float(mx), 2, float(sum(map(abs, fx))) * 2.0 ** -100))
        same("variance", text(x, y), "", close(float(xx / (n - 1)) if n > 1 else None, 3))
        same("all", text(x, y), "", close(float(xx / n), 3))
        same("deviation", text(x, y), "", close(st.stdev(x) if n > 1 else None, 3))
        same("covariance", text(x, y), "", close(float(xy / (n - 1)) if n > 1 else None, 1, size / max(n - 1, 1) * lost))
        flat = not xx or not yy
        same("correlation", text(x, y), "", close(None if flat else float(xy) / size, 1, 2.0 ** -50))
        same("slope", text(x, y), "", close(float(xy / xx) if xx else None, 3, size / float(xx) * lost * 2 if xx else 0))
        same("start", text(x, y), "", close(float(my - xy / xx * mx) if xx else None, 3, (abs(float(my)) + size / float(xx) * abs(float(mx))) * lost * 4 if xx else 0))
        same("median", text(x, y), "", equal([st.median(x)]))
        if n > 1:
            parts = rnd.choice([2, 4, 10, 100])
            for how in ["exclusive", "inclusive"]:
                same(how, text(x, y), str(parts), equal(st.quantiles(x, n=parts, method=how)))
        cuts = rnd.randrange(1, 9)
        want = [0] * cuts
        whole = [float(rnd.randrange(-3 * cuts, 3 * cuts)) for _ in range(n)]
        for a in whole:
            # Bins with whole numbers as borders, where nothing is rounded.
            if -cuts <= a <= cuts:
                want[min(int((a + cuts) // 2), cuts - 1)] += 1
        same("histogram", text(whole, y), str(cuts), "".join(f"{c} " for c in want))
        same("running", text(x, y), "", lambda answer, x=x, mx=float(mx), v=float(xx / (n - 1)) if n > 1 else None, spread=max(map(abs, x)): (
            lambda f: f[0] == str(len(x)) and abs(float(f[1]) - mx) <= spread * 1e-14 and close(v, 12, spread ** 2 * 1e-28 * len(x) + spread * 1e-15 * (v or 0) ** .5 * len(x))(f[2]) and [float(f[3]), float(f[4])] == [min(x), max(x)])(answer.split(" ")))

    def rounded(x):
        """The float next to a fraction."""
        try:
            return float(x)
        except OverflowError:
            return math.inf if x > 0 else -math.inf

    def root(x):
        """The square root of a fraction, which can be far beyond the floats."""
        k = (x.numerator.bit_length() - x.denominator.bit_length()) // 2
        return F(math.sqrt(x / F(4) ** k)) * F(2) ** k

    def near(want, bits):
        want = rounded(want)
        return lambda answer: float(answer) == want or abs(float(answer) - want) <= abs(want) * 2.0 ** (bits - 53) + 1e-323
    # Numbers whose squares or sums are too large or too small for a float, where the result is not.
    for _ in range(1500):
        n = rnd.randrange(2, 20)
        x, y = ([math.ldexp(rnd.choice([rnd.uniform(-1, 1), rnd.gauss(3, .1) / 4]), e) for _ in range(n)] for e in (rnd.choice([1024, 1023, 900, 520, 0, -500, -560, -900, -1000]) for _ in range(2)))
        fx, fy = [F(a) for a in x], [F(b) for b in y]
        mx, my = sum(fx) / n, sum(fy) / n
        xx, yy, xy = sum((a - mx) ** 2 for a in fx), sum((b - my) ** 2 for b in fy), sum((a - mx) * (b - my) for a, b in zip(fx, fy))
        size = root(xx) * root(yy)
        same("mean", text(x, y), "", lambda answer, mx=rounded(mx), most=max(map(abs, x)): abs(float(answer) - mx) <= most * 2.0 ** -50)
        same("variance", text(x, y), "", near(xx / (n - 1), 5))
        same("all", text(x, y), "", near(xx / n, 5))
        same("deviation", text(x, y), "", near(root(xx / (n - 1)), 5))
        if abs(xy) > size / 1000:
            same("covariance", text(x, y), "", near(xy / (n - 1), 14))
            same("correlation", text(x, y), "", near(xy / size, 14))
            same("slope", text(x, y), "", near(xy / xx, 14))
        middle = sorted(fx)
        same("median", text(x, y), "", near((middle[(n - 1) // 2] + middle[n // 2]) / 2, 2))
        same("running", text(x, y), "", lambda answer, mx=rounded(mx), most=max(map(abs, x)): abs(float(answer.split()[1]) - mx) <= most * 1e-14)
    # A NaN stays, in whichever half it is.
    for v in (["NaN", "1.0"], ["1.0", "NaN"], ["1.0", "2.0", "NaN", "3.0"], ["NaN", "2.0", "1.0", "3.0"]):
        same("running", " ".join([str(len(v))] + v + ["0.0"] * len(v)), "", lambda answer: answer.lower().split()[1:] == ["nan"] * 4)

    def erfc(x):
        """1 - erf(x) to 60 digits, by the series."""
        with localcontext() as c:
            c.prec = 60 + int(x * x)
            x = D(x)
            term = total = x
            n = 0
            while abs(term) > D(10) ** -(c.prec):
                n += 1
                term *= -x * x / n
                total += term / (2 * n + 1)
            # 2 / sqrt(pi)
            pi = D("3.14159265358979323846264338327950288419716939937510582097494459230781640628620899862803482534211706798214808651328230664709384460955058223172535940812848111745028410270193852110555964462294895493038196")
            if c.prec > 190:
                return None
            return 1 - total * 2 / pi.sqrt()
    for _ in range(1500):
        x = rnd.choice([rnd.uniform(-6, 6), rnd.uniform(-1.1, 1.1), rnd.uniform(0, 11), rnd.gauss(0, 1) * 1e-5, float(rnd.randrange(-5, 10))])
        c = erfc(x)
        if c is not None:
            same("erfc", repr(x), "", close(float(c), 5 if .5 < x < 1 else 4))
            same("erf", repr(x), "", close(math.erf(x), 3))
            same("pdf", repr(x), "", close(st.NormalDist().pdf(x), 6))
            # x / sqrt(2) is rounded before, and the tail makes more of that the further out it is.
            same("cdf", repr(-x), "", close(float(erfc(x / math.sqrt(2))) / 2, 5 + max(0, x) / 2))
        p = rnd.choice([rnd.random(), 10.0 ** -rnd.uniform(0, 300), 1 - 10.0 ** -rnd.uniform(1, 15), .5, .975])
        if 0 < p < 1:
            same("inverse", repr(p), "", close(st.NormalDist().inv_cdf(p), 6, 1e-15 if .4 < p < .6 else 0))
    for p, want in {"0.0": "-inf", "1.0": "inf", "-0.5": "NaN", "1.5": "NaN", "NaN": "NaN"}.items():
        same("inverse", p, "", lambda answer, want=want: answer.lower() == want.lower())
    for x, want in {"40.0": "0.0", "-40.0": "2.0", "inf": "0.0", "-inf": "2.0", "NaN": "NaN"}.items():
        same("erfc", x, "", lambda answer, want=want: answer.lower() == want.lower())


# ----- std/fft.vow -----

def fft(rnd):
    import cmath
    import math

    def near(want, size):
        """Every number is right to `size` times 2^-50."""
        def test(answer):
            got = [float(x) for x in answer.split()]
            return len(got) == len(want) and all(abs(g - w) <= size * 2.0 ** -50 for g, w in zip(got, want))
        return test

    def turns(n):
        return [cmath.exp(-2j * cmath.pi * k / n) for k in range(n)]

    def flat(v):
        return [x for c in v for x in (c.real, c.imag)]
    lengths = list(range(1, 70)) + [81, 97, 100, 125, 127, 128, 129, 210, 243, 255, 256, 257, 360, 500, 512]
    for n in lengths * 2:
        w = turns(n)
        kind = rnd.randrange(3)
        x = [complex(rnd.gauss(0, 1), rnd.gauss(0, 1)) if kind == 0 else complex(rnd.randrange(-9, 10)) if kind == 1 else complex(i == n // 2, 0) for i in range(n)]
        size = math.sqrt(sum(abs(c) ** 2 for c in x)) * math.log2(n + 1) * 4
        text = " ".join(map(repr, flat(x)))
        same("forward", text, "", near(flat([math.fsum((x[j] * w[j * k % n]).real for j in range(n)) + 1j * math.fsum((x[j] * w[j * k % n]).imag for j in range(n)) for k in range(n)]), size))
        # And back to where it was.
        same("back", text, "", near(flat(x), size))
        same("inverse", text, "", near(flat([sum(x[j] * w[j * k % n].conjugate() for j in range(n)) / n for k in range(n)]), size))
    for _ in range(1200):
        a = [float(rnd.randrange(-999, 1000)) for _ in range(rnd.choice([0, 1, 2, 3, 10, rnd.randrange(1, 80)]))]
        b = [float(rnd.randrange(-999, 1000)) for _ in range(rnd.choice([0, 1, 2, 3, 10, rnd.randrange(1, 80)]))]
        want = [0.0] * (len(a) + len(b) - 1 if a and b else 0)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                want[i + j] += x * y
        # Products of whole numbers come out right when they are rounded.
        same("convolve", " ".join(map(str, a)), " ".join(map(str, b)), lambda answer, want=want: [round(float(x)) for x in answer.split()] == want)


# ----- std/graph.vow -----

def graph(rnd):
    def reach(n, edges, a):
        """Distance by weight from `a`, by trying every edge until nothing gets shorter."""
        d = [None] * n
        d[a] = 0
        while True:
            changed = False
            for x, y, w in edges:
                if d[x] is not None and (d[y] is None or d[x] + w < d[y]):
                    d[y], changed = d[x] + w, True
            if not changed:
                return d

    def paths_fit(n, edges, a, d):
        cheapest = {}
        for x, y, w in edges:
            cheapest[x, y] = min(w, cheapest.get((x, y), w))

        def test(answer):
            got = [int(x) for x in answer.split()]
            at = 0
            for b in range(n):
                if d[b] is None:
                    if got[at] != -1:
                        return False
                    at += 1
                    continue
                if got[at] != d[b] or got[at + 1] != a:
                    return False
                # The way that is written has to be one, end at `b` and be as long as it says.
                at += 1
                way = [got[at]]
                while way[-1] != b:
                    at += 1
                    way.append(got[at])
                at += 1
                if any(e not in cheapest for e in zip(way, way[1:])) or sum(cheapest[e] for e in zip(way, way[1:])) != d[b]:
                    return False
            return at == len(got)
        return test
    for _ in range(4000):
        n = rnd.choice([0, 1, 2, 3, 5, 8, rnd.randrange(1, 30)])
        m = rnd.choice([0, n, 2 * n, rnd.randrange(3 * n + 1)]) if n else 0
        most = rnd.choice([1, 3, 1000, 10**17])
        edges = [(rnd.randrange(n), rnd.randrange(n), rnd.randrange(most)) for _ in range(m)]
        if rnd.random() < .5:
            # Without cycles, in an order that nobody sees.
            names = rnd.sample(range(n), n)
            edges = [(names[min(x, y)], names[max(x, y)], w) for x, y, w in edges if x != y]
        text = " ".join(map(str, [n] + [x for e in edges for x in e]))
        steps = [reach(n, [(x, y, 1) for x, y, _ in edges], a) for a in range(n)]
        if n:
            a = rnd.randrange(n)
            same("steps", text, str(a), "".join(f"{-1 if x is None else x} " for x in steps[a]))
            same("paths", text, str(a), paths_fit(n, edges, a, reach(n, edges, a)))
        same("degree", text, "", "".join(f"{sum(e[0] == a for e in edges)} " for a in range(n)))
        there = {(x, y) for x, y, _ in edges}
        cyclic = any(steps[y][x] is not None for x, y, _ in edges)

        def ordered(answer, n=n, there=there, cyclic=cyclic):
            word, *v = answer.split()
            v = [int(x) for x in v]
            if word == "cycle":
                return cyclic and len(set(v)) == len(v) > 0 and all(e in there for e in zip(v, v[1:] + v[:1]))
            return not cyclic and sorted(v) == list(range(n)) and all(v.index(x) < v.index(y) for x, y in there)
        same("order", text, "", ordered)

        def grouped(answer, n=n, steps=steps, there=there):
            count, rest = answer.split(":")
            g = [int(x) for x in rest.split()]
            return len(g) == n and set(g) == set(range(int(count))) and all(g[x] <= g[y] for x, y in there) and all(
                (g[x] == g[y]) == (steps[x][y] is not None and steps[y][x] is not None) for x in range(n) for y in range(n))
        same("groups", text, "", grouped)
        either = [(x, y, w) for e in edges for x, y, w in (e, (e[1], e[0], e[2]))]
        linked = [reach(n, either, a) for a in range(n)]

        def parts(answer, n=n, linked=linked):
            g = [int(x) for x in answer.split(":")[1].split()]
            return len(g) == n and all((g[x] == g[y]) == (linked[x][y] is not None) for x in range(n) for y in range(n))
        same("both", text, "", parts)
        # Prim's way, node by node, for the sum of the cheapest tree.
        left, total, count = set(range(n)), 0, 0
        while left:
            part = {left.pop()}
            while True:
                w = min((w for x, y, w in either if x in part and y in left), default=None)
                if w is None:
                    break
                y = next(y for x, y, v in either if v == w and x in part and y in left)
                part.add(y)
                left.discard(y)
                total, count = total + w, count + 1

        def tree(answer, n=n, edges=edges, total=total, count=count, linked=linked):
            v = [int(x) for x in answer.split()]
            t = list(zip(v[::3], v[1::3], v[2::3]))
            if len(t) != count or sum(w for _, _, w in t) != total or any(e not in edges for e in t):
                return False
            again = [(x, y, w) for e in t for x, y, w in (e, (e[1], e[0], e[2]))]
            return not n or all((a is None) == (b is None) for a, b in zip(reach(n, again, 0), linked[0]))
        same("tree", text, "", tree)
    # The greatest i64 stands for all sums that are greater; without a way it is still -1.
    same("paths", "5 0 1 9223372036854775807 1 2 1 2 3 9223372036854775807", "0", "0 0 9223372036854775807 0 1 9223372036854775807 0 1 2 9223372036854775807 0 1 2 3 -1 ")
    same("paths", "4 0 1 9223372036854775807 1 2 1 0 3 5 3 2 7", "0", "0 0 9223372036854775807 0 1 12 0 3 2 5 0 3 ")


# ----- std/lru.vow, std/trie.vow, std/bloom.vow -----

def lru(rnd):
    import collections
    for _ in range(6000):
        most = rnd.choice([1, 2, 3, 8, 40])
        d, ops, want = collections.OrderedDict(), [], []
        for i in range(rnd.randrange(1, 120)):
            key = "k" + str(rnd.randrange(rnd.choice([2, most + 2, 3 * most])))
            op = rnd.choice("ppppggghro")
            ops += [op, key]
            if op == "p":
                if key in d:
                    want.append(f"{key}={d.pop(key)}")
                    d[key] = str(i)
                else:
                    d[key] = str(i)
                    want.append("=".join(d.popitem(last=False)) if len(d) > most else "-")
            elif op == "g":
                want.append(d.get(key, "none"))
                if key in d:
                    d.move_to_end(key)
            elif op == "h":
                want.append("true" if key in d else "false")
            elif op == "r":
                want.append(f"{key}={d.pop(key)}" if key in d else "-")
            else:
                want.append("=".join(d.popitem(last=False)) if d else "-")
        same("run", " ".join(ops), str(most), " ".join(want + ["|"] + [f"{k}={v}" for k, v in reversed(d.items())]) + " ")


def trie(rnd):
    for _ in range(5000):
        letters = rnd.choice(["ab", "abc", "abcdefgh", "a\u00e9\U0001f600", "/x\u007f"])
        def word(most=6):
            return "".join(rnd.choice(letters) for _ in range(rnd.randrange(most)))
        d, ops, want = {}, [], []
        for i in range(rnd.randrange(1, 80)):
            op = rnd.choice("ppppgrlu")
            key = word(12 if op == "l" else 6) if rnd.random() < .7 or not d else rnd.choice(list(d))
            ops += [op, "." + key]
            if op == "p":
                want.append(d.get(key, "-"))
                d[key] = str(i)
            elif op == "g":
                want.append(d.get(key, "none"))
            elif op == "r":
                want.append(d.pop(key, "-"))
            elif op == "l":
                best = max((k for k in d if key.startswith(k)), key=len, default=None)
                want.append("none" if best is None else f"{len(best.encode())}={d[best]}")
            else:
                most = i % 7
                want.append("[" + "".join("." + k + "," for k in sorted((k for k in d if k.startswith(key)), key=str.encode)[:most]) + "]")
        same("run", " ".join(ops), "", " ".join(want + ["|"] + [f".{k}={d[k]}" for k in sorted(d, key=str.encode)]) + " ")


def bloom(rnd):
    # The program adds `count` texts with a prefix, looks for all of them and for as many others: how many of them it finds is checked here.
    for i, (count, wrong) in enumerate([(1, .01), (2, .5), (100, .1), (1000, .01), (1000, .3), (20000, .01), (20000, .001), (50000, .02), (100000, .05), (3000, 1e-6), (0, .01), (10, 0.0), (10, 1.0)]):
        def right(answer, count=count, wrong=wrong):
            found, others, bits = map(int, answer.split())
            part = min(max(wrong, 1e-15), .5)
            expected = 200000 * part
            size = max(count, 1) * -math.log(part) / math.log(2) ** 2
            return found == count and size <= bits <= size + 64 and others <= expected * 1.25 + 5 * expected ** .5 + 1 and (count < 1000 or others >= expected * .6 - 5 * expected ** .5 - 1)
        import math
        for seed in range(3):
            same("count", f"{count} {wrong!r}", str(seed * 12345), right)
    # The bits, which must never change: a filter can be saved.
    m64 = (1 << 64) - 1

    def turn(x, n):
        return (x << n | x >> 64 - n) & m64

    def mix(x):
        x = (x ^ x >> 30) * 0xBF58476D1CE4E5B9 & m64
        x = (x ^ x >> 27) * 0x94D049BB133111EB & m64
        return x ^ x >> 31

    def siphash(k, l, text):
        a, b, c, d = k ^ 0x736F6D6570736575, l ^ 0x646F72616E646F6D, k ^ 0x6C7967656E657261, l ^ 0x7465646279746573

        def step(a, b, c, d):
            a, c = (a + b) & m64, (c + d) & m64
            b, d, a = turn(b, 13) ^ a, turn(d, 16) ^ c, turn(a, 32)
            a, c = (a + d) & m64, (c + b) & m64
            return a, turn(b, 17) ^ c, turn(c, 32), turn(d, 21) ^ a
        text += bytes(7 - len(text) % 8) + bytes([len(text) & 255])
        for i in range(0, len(text), 8):
            w = int.from_bytes(text[i:i + 8], "little")
            a, b, c, d = step(a, b, c, d ^ w)
            a ^= w
        c ^= 255
        for _ in range(3):
            a, b, c, d = step(a, b, c, d)
        return a ^ b ^ c ^ d
    for _ in range(3000):
        text, seed = "".join(rnd.choice("abc \u00e9\0") for _ in range(rnd.randrange(40))), rnd.randrange(-2**63, 2**63)
        h, words = siphash(seed & m64, mix(seed & m64), text.encode()), [0] * 5
        go = mix(h) | 1
        for _ in range(6):
            words[(h >> 7) % 5] |= 1 << (h & 63)
            h = (h + go) & m64
        same("bits", text, str(seed), "".join(f"{w - (w >> 63 << 64)} " for w in words))


# ----- std/fuzzy.vow -----

def fuzzy(rnd):
    import functools
    import unicodedata

    def distance(a, b, swaps):
        @functools.cache
        def d(i, j):
            if not i or not j:
                return i + j
            best = min(d(i - 1, j) + 1, d(i, j - 1) + 1, d(i - 1, j - 1) + (a[i - 1] != b[j - 1]))
            if swaps and i > 1 and j > 1 and a[i - 1] == b[j - 2] and a[i - 2] == b[j - 1]:
                best = min(best, d(i - 2, j - 2) + 1)
            return best
        # Step by step, so that a long text does not go too deep.
        for i in range(len(a) + 1):
            for j in range(len(b) + 1):
                d(i, j)
        return d(len(a), len(b))

    def worth(s, j):
        c, before = s[j], s[j - 1] if j else "\n"
        if not before.isalnum():
            return 24 if c.isalnum() or c == "_" else 16
        return 22 if c.isupper() and not before.isupper() or c.isdigit() and not before.isdigit() else 16

    def value(s, at):
        gaps = [b - a - 1 for a, b in zip(at, at[1:])]
        return sum(worth(s, j) for j in at) + sum(8 if g == 0 else -2 - g for g in gaps)

    def fits(q, c):
        return q == c or q == c.lower()

    def best(q, s):
        """The best score of all ways to place the letters, by trying them."""
        @functools.cache
        def go(i, j):
            if not fits(q[i], s[j]):
                return None
            if i == 0:
                return worth(s, j)
            before = [x + (8 if k == j - 1 else -2 - (j - k - 1)) for k in range(j) if (x := go(i - 1, k)) is not None]
            return max(before) + worth(s, j) if before else None
        return max((x for j in range(len(s)) if (x := go(len(q) - 1, j)) is not None), default=None)

    def well_found(q, s):
        want = best(q, s) if q else 0

        def test(answer):
            if want is None or answer == "none":
                return want is None and answer == "none"
            score, *at = map(int, answer.split())
            return score == want and len(at) == len(q) and all(a < b for a, b in zip(at, at[1:])) and all(fits(c, s[j]) for c, j in zip(q, at)) and (not q or value(s, at) == want)
        return test

    def word(letters, most):
        return "".join(rnd.choice(letters) for _ in range(rnd.randrange(most + 1)))
    for i in range(5000):
        letters = rnd.choice(["ab", "abcdef", "ae\u00e9\u0111\u4e2d\U0001f600", "abcdefghijklmnopqrstuvwxyz"])
        a = word(letters, 12)
        b = word(letters, 12) if rnd.random() < .5 else "".join(c for c in a if rnd.random() < .9) + word(letters, 1)
        if i % 100 == 0:
            a, b = word(letters, 150), word(letters, 150)
        elif i % 10 == 0:
            n = rnd.choice([62, 63, 64, 65, 66])
            a = "".join(rnd.choice(letters) for _ in range(n))
            b = "".join(rnd.choice(letters) if rnd.random() < .1 else c for c in a) + word(letters, 6)
        d = distance(a, b, False)
        same("distance", a, b, str(d))
        same("typos", a, b, str(distance(a, b, True)))
        same("likeness", a, b, lambda answer, want=1 - d / max(len(a), len(b)) if a or b else 1.0: abs(float(answer) - want) < 1e-15)
        s = word("abAB_/1 \u00e9\u00c9", 14)
        q = word("ab1\u00e9A", 4)
        same("find", q, s, well_found(q, s))
        words = [word(letters, 8) for _ in range(rnd.randrange(8))]
        near = [distance(a, w, True) for w in words]
        same("closest", a, "/".join(words), str(near.index(min(near)) if near and min(near) <= max(len(a) // 3, 1) else -1) if words != [""] else lambda answer: True)
        names = [word("abAB_1", 8) + "x" for _ in range(rnd.randrange(1, 12))]
        q = word("abx", 3)
        scores = {k: best(q, n) if q else 0 for k, n in enumerate(names)}
        order = sorted((k for k in scores if scores[k] is not None), key=lambda k: (-scores[k], len(names[k]), k))
        same("rank", q, "/".join(names), "".join(f"{k} " for k in order[:5]))


# ----- std/grammar.vow -----

def grammar(rnd):
    sys.setrecursionlimit(20000)

    class Long(Exception):
        pass

    def written(c, inside):
        """A character in a text with quotes, or in a set."""
        plain = {"\n": "\\n", "\t": "\\t", "\r": "\\r"}
        if c in plain:
            return plain[c]
        if c in ("]\\-^" if inside else "\"\\"):
            return "\\" + c
        return f"\\u{{{ord(c):x}}}" if rnd.random() < .1 else c

    def shown(c):
        return {"\n": "\\n", "\t": "\\t", "\r": "\\r", '"': '\\"', "\\": "\\\\"}.get(c, c)

    def part(p, tight=0):
        """The part as a text; `tight`: 0 in a choice, 1 in a row, 2 before a sign."""
        kind = p[0]
        if kind == "literal":
            s = '"' + "".join(written(c, False) for c in p[1]) + '"'
        elif kind == "set":
            s = "[" + "^" * p[2] + "".join(written(a, True) + ("-" + written(b, True) if a != b else "") for a, b in p[1]) + "]"
        elif kind == "any":
            s = "."
        elif kind == "call":
            s = p[1]
        elif kind in "*+?":
            s = part(p[1], 2) + rnd.choice(["", "", " "]) + kind
            return f"({s})" if tight > 1 else s
        elif kind in "&!":
            s = kind + part(p[1], 2 if p[1][0] in ("row", "choice") else 1)
            return f"({s})" if tight > 1 else s
        elif kind == "row":
            s = rnd.choice([" ", "  ", "\n  ", " # and\n"]).join(part(q, 1) for q in p[1])
            return f"({s})" if tight else s
        else:
            s = " / ".join(part(q, 0 if q[0] == "row" else 1) for q in p[1])
            return f"( {s})"
        return s

    def random_part(names, depth):
        x = rnd.random()
        if depth <= 0 or x < .5:
            y = rnd.random()
            if y < .4:
                return "call", rnd.choice(names)
            if y < .8:
                return "literal", "".join(rnd.choice("ab(\u00e9,") for _ in range(rnd.choice([1, 1, 1, 2, 0])))
            if y < .95:
                other = rnd.random() < .3
                pairs = [tuple(sorted(rnd.choice("ab0-^]\u00e9\u4e2d") for _ in range(2))) if rnd.random() < .5 else (c := rnd.choice("ab0(\\"), c) for _ in range(rnd.randrange(0 if other else 1, 3))]
                return "set", pairs, other
            return "any",
        if x < .72:
            return "row", [random_part(names, depth - 1) for _ in range(rnd.randrange(2, 4))]
        if x < .85:
            return "choice", [random_part(names, depth - 1) for _ in range(rnd.randrange(2, 4))]
        return rnd.choice("**+??&!"), random_part(names, depth - 1)

    def empty(p, known):
        kind = p[0]
        if kind == "literal":
            return not p[1]
        if kind == "call":
            return known[p[1]]
        if kind == "row":
            return all(empty(q, known) for q in p[1])
        if kind == "choice":
            return any(empty(q, known) for q in p[1])
        return empty(p[1], known) if kind == "+" else kind in "*?&!"

    def begins(p, known):
        kind = p[0]
        if kind == "call":
            return {p[1]}
        if kind == "row":
            out = set()
            for q in p[1]:
                out |= begins(q, known)
                if not empty(q, known):
                    break
            return out
        if kind == "choice":
            return set().union(*(begins(q, known) for q in p[1]))
        return begins(p[1], known) if kind in "*+?&!" else set()

    def endless(rules):
        known = dict.fromkeys(rules, False)
        while (new := {n: empty(p, known) for n, (_, p) in rules.items()}) != known:
            known = new
        to = {n: begins(p, known) for n, (_, p) in rules.items()}

        def reached(n):
            seen, left = set(), list(to[n])
            while left:
                m = left.pop()
                if m not in seen:
                    seen.add(m)
                    left += to[m]
            return seen
        return any(n in reached(n) for n in rules)

    def read(rules, numbers, s):
        """The nodes, or the place and what was missing. Without keeping anything: only texts that need few steps are used."""
        far, wanted, steps, places = 0, [], 0, [len(c.encode()) for c in s]
        for i in range(len(places)):
            places[i] += places[i - 1] if i else 0
        places = [0, *places]

        def miss(at, what, quiet, word):
            nonlocal far, wanted
            if quiet or at == word or at < far:
                return
            if at > far:
                far, wanted = at, []
            if what not in wanted:
                wanted.append(what)

        def skip(at, word):
            if word is not None or "_" not in rules:
                return at
            while (r := run(rules["_"][1], at, at, True)) and r[0] > at:
                at = r[0]
            return at

        def run(p, at, word, quiet):
            """The place behind the part and its nodes, or None. `word`: where the word began that is being read."""
            nonlocal steps
            steps += 1
            if steps > 20000:
                raise Long
            kind = p[0]
            if kind == "row":
                nodes = []
                for q in p[1]:
                    if not (r := run(q, at, word, quiet)):
                        return None
                    at, nodes = r[0], nodes + r[1]
                return at, nodes
            if kind == "choice":
                for q in p[1]:
                    if r := run(q, at, word, quiet):
                        return r
                return None
            if kind == "?":
                return run(p[1], at, word, quiet) or (at, [])
            if kind in ("*", "+"):
                nodes = []
                if kind == "+":
                    if not (r := run(p[1], at, word, quiet)):
                        return None
                    at, nodes = r
                while (r := run(p[1], at, word, quiet)) and r[0] > at:
                    at, nodes = r[0], nodes + r[1]
                return at, nodes
            if kind == "&":
                return (at, []) if run(p[1], at, word, quiet) else None
            if kind == "!":
                if not run(p[1], at, word, True):
                    return at, []
                miss(skip(at, word), "something else", quiet, word)
                return None
            at = skip(at, word)
            if kind == "call":
                is_word, body = rules[p[1]]
                starts = is_word and word is None
                r = run(body, at, at if starts else word, quiet)
                if not r:
                    if starts:
                        miss(at, p[1], quiet, None)
                    return None
                if word is not None:
                    return r[0], []
                nodes = [] if is_word else r[1]
                return r[0], nodes if p[1][0] == "_" else [(numbers[p[1]], places[at], places[r[0]], nodes)]
            c = s[at] if at < len(s) else None
            if kind == "literal":
                if s.startswith(p[1], at):
                    return at + len(p[1]), []
                miss(at, '"' + "".join(map(shown, p[1])) + '"', quiet, word)
            elif kind == "any":
                if c is not None:
                    return at + 1, []
                miss(at, "a character", quiet, word)
            else:
                if c is not None and any(a <= c <= b for a, b in p[1]) != p[2]:
                    return at + 1, []
                miss(at, "[" + "^" * p[2] + "".join(shown(a) + ("-" + shown(b) if a != b else "") for a, b in p[1]) + "]", quiet, word)
            return None
        r = run(("call", next(iter(rules))), 0, None, False)
        if r:
            at = skip(r[0], None)
            if at == len(s):
                return r[1]
            miss(at, "the end", False, None)
        return far, wanted

    def flat(nodes, start, out):
        for rule, a, b, below in nodes:
            place = len(out)
            out.append(None)
            flat(below, start, out)
            out[place] = f"{rule},{a},{b},{len(out)} "
        return out

    def some_text(rules, p, left):
        """A text that may fit."""
        kind = p[0]
        gap = rnd.choice(["", "", " ", "\n"]) if "_" in rules else ""
        if kind == "literal":
            return gap + p[1]
        if kind == "any":
            return gap + rnd.choice("ab\u00e9 ")
        if kind == "set":
            return gap + (rnd.choice("ab(0") if p[2] or not p[1] else rnd.choice([c for pair in p[1] for c in pair]))
        if left <= 0:
            return ""
        if kind == "call":
            return some_text(rules, rules[p[1]][1], left - 1)
        if kind == "row":
            return "".join(some_text(rules, q, left - 1) for q in p[1])
        if kind == "choice":
            return some_text(rules, rnd.choice(p[1]), left - 1)
        if kind in "&!":
            return ""
        n = rnd.randrange(3) if kind == "*" else rnd.randrange(1, 3) if kind == "+" else rnd.randrange(2)
        return "".join(some_text(rules, p[1], left - 1) for _ in range(n))

    good = []
    while len(cases) < 40000:
        names = rnd.sample(["a", "b1", "_c", "D_d", "e"], rnd.randrange(1, 6))
        rules = {n: (rnd.random() < .35, random_part(names, rnd.randrange(1, 4))) for n in names}
        if rnd.random() < .6:
            rules["_"] = True, rnd.choice([("*", ("set", [(" ", " "), ("\n", "\n")], False)), ("literal", " "), ("+", ("choice", [("literal", " "), ("literal", "\n")]))])
        text = "".join(f"{n}{rnd.choice(['', ' '])}{':=' if w and n != '_' else '='} {part(p)}\n" for n, (w, p) in rules.items())
        # A rule has its number from the place where its name stands first.
        numbers = {}
        for n in re.findall(r"[A-Za-z_][A-Za-z0-9_]*", re.sub(r'"(\\.|[^"\\])*"|\[(\\.|[^\]\\])*\]|#.*', " ", text)):
            numbers.setdefault(n, len(numbers))
        if endless(rules):
            same("read", text, "", "wrong")
            continue
        good.append(text)
        for _ in range(8):
            s = some_text(rules, ("call", names[0]), 12)[:60]
            for _ in range(rnd.choice([0, 0, 1, 2])):
                i = rnd.randrange(len(s) + 1)
                s = s[:i] + rnd.choice(["", "a", "b", " ", "(", "\u00e9", ",", "0"]) + s[i + rnd.randrange(2):]
            try:
                r = read(rules, numbers, s)
            except Long:
                continue
            if isinstance(r, list):
                same("tree", text, s, "".join(flat(r, 0, [])))
                continue
            at, wanted = r
            before = s[:at]
            if len(wanted) <= 20:
                words = " or ".join(filter(None, [", ".join(wanted[:-1]), wanted[-1]]))
                same("tree", text, s, f"line {before.count(chr(10)) + 1}, column {len(before) - before.rfind(chr(10))}: expected {words}")

    # The language of grammars as a grammar: it takes the same texts, apart from rules that are missing, there twice, or without an end.
    own = r"""
grammar = rule+
rule = name (":=" / "=") choice
choice = row ("/" row)*
row = item*
item = [&!] item / one [*+?]?
one = !(name (":=" / "=")) name / text / set / "." / "(" choice ")"
name := [A-Za-z0-9_]+
text := '"' (!'"' char)* '"' / "'" (!"'" char)* "'"
set := "[" "^" (!"]" pair)* "]" / "[" (!"]" pair)+ "]"
pair := char "-" !"]" char / char
char := "\\u{" hex hex? hex? hex? hex? hex? "}" / "\\" [ntr\\"'\]\-\^] / [^\\\n]
hex := [0-9a-fA-F]
_ := [ \t\n\r]+ / "#" [^\n]*
"""
    for _ in range(6000):
        s = rnd.choice(good)
        for _ in range(rnd.randrange(1, 4)):
            i = rnd.randrange(len(s) + 1)
            s = s[:i] + rnd.choice(["", "", *"()[]\"'/*=:-^&!.# \\", "\\u{", "\n"]) + s[i + rnd.randrange(3):]
        same("alike", own, s, "yes")


# ----- std/jsonrpc.vow -----

def jsonrpc(rnd):
    import json

    def load(s):
        return json.loads(s, parse_constant=lambda x: json.loads(""))

    def server(s):
        """What the specification asks for, and the number of calls that were made."""
        n = 0

        def failed(id, code, data=None):
            return {"jsonrpc": "2.0", "id": id, "error": {"code": code} | ({"data": data} if data else {})}

        def one(x):
            nonlocal n
            if not isinstance(x, dict):
                return failed(None, -32600)
            id = x.get("id")
            known = id is None or type(id) in (int, float, str)
            if x.get("jsonrpc") != "2.0" or not known or not isinstance(x.get("method"), str) or "params" in x and not isinstance(x["params"], (list, dict)):
                return failed(id if known else None, -32600)
            n += 1
            m, p = x["method"], x.get("params", [])
            if m == "subtract":
                a, b = (p.get("minuend", 0), p.get("subtrahend", 0) if "minuend" in p else 0) if isinstance(p, dict) else [*p, 0, 0][:2]
                r = {"result": (a if type(a) is int else 0) - (b if type(b) is int else 0)}
            elif m in ("count", "null"):
                r = {"result": n if m == "count" else None}
            else:
                r = {"error": {"refuse": {"code": -32602}, "fail": {"code": 7, "data": n}}.get(m, {"code": -32601})}
            return {"jsonrpc": "2.0", "id": id} | r if "id" in x else None
        try:
            x = load(s)
        except ValueError:
            return 0, failed(None, -32700, "parse")
        if not isinstance(x, list) or not x:
            r = one(x)
        else:
            r = [y for x in x if (y := one(x)) is not None] or None
        return n, r

    def bare(x):
        """Without the words for people, which are there."""
        if isinstance(x, list):
            return [bare(y) for y in x]
        if isinstance(x, dict) and "error" in x:
            message = x["error"].pop("message")
            assert message and isinstance(message, str)
            if x["error"]["code"] == -32700:
                assert "column" in x["error"]["data"]
                x["error"]["data"] = "parse"
        return x

    def alike(want):
        def test(answer):
            n, _, r = answer.partition(" ")
            return int(n) == want[0] and (bare(json.loads(r)) if r else None) == want[1] and repr(json.loads(r) if r else None).count("1.0") == repr(want[1]).count("1.0")
        return test

    def value(depth=2):
        x = rnd.random()
        if x < .3 and depth:
            return [value(depth - 1) for _ in range(rnd.randrange(3))]
        if x < .5 and depth:
            return {rnd.choice(["minuend", "subtrahend", "a"]): value(depth - 1) for _ in range(rnd.randrange(3))}
        return rnd.choice([None, True, 1, -7, 42, 2.5, "", "x", "\u00e9\"\n"])

    def request():
        if rnd.random() < .05:
            return value()
        x = {"jsonrpc": "2.0", "method": rnd.choice(["subtract", "count", "null", "refuse", "fail", "foo", "\u00e9"])}
        if rnd.random() < .7:
            x["params"] = rnd.choice([[42, 23], {"minuend": 42, "subtrahend": 23}, [], {}, value()])
        if rnd.random() < .8:
            x["id"] = rnd.choice([1, 2, "a", "\u00e9", 1.5, value(), rnd.choice([2**63 - 1, 2**63, -2**63 - 1, 12345678901234567890, 10**30 + 1])])
        if rnd.random() < .1:
            x[rnd.choice(["jsonrpc", "method", "more"])] = value()
        if rnd.random() < .05:
            del x[rnd.choice(["jsonrpc", "method"])]
        items = list(x.items())
        rnd.shuffle(items)
        return dict(items)

    def text(x):
        s = json.dumps(x, ensure_ascii=rnd.random() < .5, indent=rnd.choice([None, None, 1]))
        if rnd.random() < .15:
            i = rnd.randrange(len(s) + 1)
            s = s[:i] + rnd.choice(["", ",", "]", "{", "\"", "1", " "]) + s[i + rnd.randrange(3):]
        return s

    def response(s):
        try:
            return understood(load(s))
        except ValueError:
            return "bad"

    def all_of(s):
        try:
            x = load(s)
        except ValueError:
            return ["bad"]
        return [understood(y) for y in reversed(x)] if isinstance(x, list) else [understood(x)]

    def understood(x):
        if not isinstance(x, dict) or x.get("jsonrpc") != "2.0" or "id" not in x or ("result" in x) == ("error" in x):
            return "bad"
        if "result" in x:
            return {"id": x["id"], "result": x["result"]}
        e = x["error"]
        if not isinstance(e, dict) or type(e.get("code")) is not int or not isinstance(e.get("message"), str):
            return "bad"
        return {"id": x["id"], "code": e["code"], "why": e["message"], "data": e.get("data")}
    before = "{}"
    for _ in range(12000):
        s = text(request() if rnd.random() < .6 else [request() for _ in range(rnd.randrange(5))])
        same("serve", s, "", alike(server(s)))
        x = {"jsonrpc": "2.0", "id": value(), "result": value()}
        if rnd.random() < .5:
            del x["result"]
            x["error"] = {"code": rnd.choice([1, -32601, value()]), "message": rnd.choice(["no", value()]), "data": value()}
            if rnd.random() < .3:
                del x["error"][rnd.choice(["code", "message", "data"])]
        if rnd.random() < .2:
            x[rnd.choice(["result", "error", "jsonrpc", "id"])] = value()
        if rnd.random() < .1:
            del x[rnd.choice(list(x))]
        s = text(x)
        same("read", s, "", lambda answer, want=response(s): json.loads(answer) == want)
        s, before = f"[{s}, {before}]" if rnd.random() < .7 else s, s
        same("all", s, "", lambda answer, want=all_of(s): json.loads(answer) == want)

    def frames(s):
        at, out = 0, ""
        while True:
            head, end, rest = s[at:].partition(b"\r\n\r\n")
            if not end:
                return out + ("bad" if len(head) > 8192 else "more")
            n = None
            for line in head.split(b"\r\n"):
                name, colon, x = line.partition(b":")
                if name.lower() == b"content-length":
                    x = int(x) if re.fullmatch(rb"\s*-?[0-9]+\s*", x) else -1
                    n = x if n in (None, x) else -1
            if n is None or not 0 <= n <= 50:
                return out + "bad"
            if len(rest) < n:
                return out + "more"
            at += len(head) + 4
            out += f"{at}-{at + n} "
            at += n
    for _ in range(4000):
        s = b""
        for _ in range(rnd.randrange(4)):
            body = rnd.choice(["", "{}", "\u00e9 x", "a\r\n\r\nb", "x" * 50, "x" * 51]).encode()
            n = rnd.choice([str(len(body))] * 12 + ["x", "", "-1", "99999999999999999999", "3"])
            lines = [f"{rnd.choice(['Content-Length', 'content-length'])}:{rnd.choice(['', ' ', '  '])}{n}"]
            if rnd.random() < .3:
                lines.insert(rnd.randrange(2), rnd.choice(["Content-Type: a", "nothing", "", "X:", lines[0], "Content-Length: 3"]))
            s += "\r\n".join(lines).encode() + b"\r\n\r\n" + body
        s = s[:rnd.choice([len(s)] * 3 + [rnd.randrange(len(s) + 1)])]
        same("frames", s, "", frames(s))
    same("frames", b"x" * 9000, "", "bad")


# ----- std/rrule.vow -----

def rrule(rnd):
    import signal
    import zoneinfo
    need("the files of time zones")
    need("dateutil")
    from dateutil import rrule as dr

    class TooLong(Exception):
        """Not a TimeoutError: that is an OSError, which `import` takes for a file that is not there."""

    def give_up(*_):
        raise TooLong
    signal.signal(signal.SIGALRM, give_up)

    def in_time(work):
        """What `work` gives, or None if it takes more than 10 ms. The alarm can also come while it is being switched off, so that is inside."""
        try:
            # Again after a second, should the first one come where Python drops exceptions.
            signal.setitimer(signal.ITIMER_REAL, .01, 1)
            try:
                return work()
            finally:
                signal.setitimer(signal.ITIMER_REAL, 0)
        except TooLong:
            return None
    days = ["MO", "TU", "WE", "TH", "FR", "SA", "SU"]

    def some(values, most=3):
        v = rnd.sample(values, rnd.randrange(1, min(most, len(values)) + 1))
        # One that stands there again changes nothing.
        return ",".join(map(str, v + rnd.sample(v, 1) if rnd.random() < .1 else v))

    def both(high, least=1):
        return [n for n in range(-high, high + 1) if abs(n) >= least]
    for _ in range(4000):
        unit = rnd.choice(["YEARLY"] * 4 + ["MONTHLY"] * 4 + ["WEEKLY"] * 3 + ["DAILY"] * 2 + ["HOURLY", "MINUTELY", "SECONDLY"])
        parts = []
        long, short = unit in ("YEARLY", "MONTHLY"), unit in ("HOURLY", "MINUTELY", "SECONDLY")
        if rnd.random() < .5:
            parts.append(f"INTERVAL={rnd.choice([1, 2, 3, 5, 7, 12, 90])}")
        week = rnd.random() < .3
        start = rnd.choice(days)
        if week:
            parts.append(f"WKST={start}")
        if rnd.random() < .3:
            parts.append("BYMONTH=" + some(range(1, 13)))
        weeks = unit == "YEARLY" and rnd.random() < .2
        if weeks:
            parts.append("BYWEEKNO=" + some([n for n in both(53) if n > -52]))
        if (unit == "YEARLY" or short) and rnd.random() < .15:
            parts.append("BYYEARDAY=" + some(both(366), 8))
        if unit != "WEEKLY" and rnd.random() < .25:
            parts.append("BYMONTHDAY=" + some(both(31), 5))
        if rnd.random() < .5:
            if long and not weeks and rnd.random() < .6:
                # Plain and numbered days in one list are both allowed by the RFC; dateutil then finds none.
                parts.append("BYDAY=" + ",".join(f"{rnd.choice(both(53 if unit == 'YEARLY' else 5))}{d}" for d in rnd.sample(days, rnd.randrange(1, 4))))
            else:
                parts.append("BYDAY=" + some(days, 5))
        for name, high in ("BYHOUR", 24), ("BYMINUTE", 60), ("BYSECOND", 60):
            if rnd.random() < .15:
                parts.append(f"{name}=" + some(range(high)))
        first = datetime.datetime(rnd.randrange(1950, 2090), rnd.randrange(1, 13), rnd.randrange(1, 29), rnd.randrange(24), rnd.randrange(60), rnd.randrange(60))
        if not weeks and any(p.startswith("BY") for p in parts) and rnd.random() < .25:
            parts.append("BYSETPOS=" + some(both(5)))
            if unit == "WEEKLY":
                # dateutil counts the places in the first week from the start on, not from its first day.
                first -= datetime.timedelta(days=(first.weekday() - days.index(start if week else "MO")) % 7)
                first = first.replace(hour=0, minute=0, second=0)
        if not weeks and rnd.random() < .2:
            parts.append(f"COUNT={rnd.randrange(1, 30)}")
        elif rnd.random() < .2:
            parts.append(f"UNTIL={first + datetime.timedelta(days=rnd.choice([1, 40, 800])):%Y%m%dT%H%M%S}")
        rnd.shuffle(parts)
        rule = ";".join([f"FREQ={unit}"] + parts)
        if rnd.random() < .1:
            rule = "RRULE:" + rule.lower()
        # For a rule that never fits dateutil can search for hours, so it does not look far ahead, and what takes it 10 ms is left out.
        end = first + datetime.timedelta(days=30 * 366 if long else 5 * 366 if unit in ("WEEKLY", "DAILY") else 60)

        def theirs():
            want = []
            r = dr.rrulestr(rule.upper().removeprefix("RRULE:"), dtstart=first)
            for t in r.replace(until=min(end, r._until or end), count=None):
                if len(want) == min(25, r._count or 25):
                    break
                want.append(int(t.replace(tzinfo=datetime.timezone.utc).timestamp()))
                if short and len(want) == 8:
                    break
            return want
        try:
            want = in_time(theirs)
        except (ValueError, IndexError):
            continue
        if want is None:
            continue
        begin = int(first.replace(tzinfo=datetime.timezone.utc).timestamp())

        def new_year(t):
            t = datetime.datetime(1970, 1, 1) + datetime.timedelta(seconds=t)
            return t.month == 1 and t.day < 4
        if weeks:
            # dateutil has the first days of January in week 53 where they are in week 52, as in 2039; those are compared below.
            want = [t for t in want if not new_year(t)]

        def fits(answer, want=want, weeks=weeks, end=int(end.replace(tzinfo=datetime.timezone.utc).timestamp()), most=8 if short else 25):
            got = [int(x) for x in answer.split() if x != "wrong"]
            if weeks:
                got = [t for t in got if not new_year(t)]
                return "wrong" not in answer and all(a == b for a, b in zip(got, want)) and (len(got) > 8 or len(got) >= len(want))
            return "wrong" not in answer and [t for t in got if t <= end][:most] == want[:most]
        same("times", rule, str(begin), fits)
    for _ in range(600):
        weeks = rnd.sample(both(53), rnd.randrange(1, 4))
        day = first = datetime.date(rnd.randrange(1900, 2100), rnd.randrange(1, 13), rnd.randrange(1, 29))
        want = []
        while len(want) < 26 and day.year < first.year + 60:
            year, week, _ = day.isocalendar()
            if week in weeks or week - datetime.date(year, 12, 28).isocalendar()[1] - 1 in weeks:
                want.append((day - datetime.date(1970, 1, 1)).days * 86400)
            day += datetime.timedelta(days=1)
        same("times", "FREQ=YEARLY;BYWEEKNO=" + ",".join(map(str, weeks)), str((first - datetime.date(1970, 1, 1)).days * 86400), " ".join(map(str, want)))
    # In zones whose clocks change: the same time on the wall, by zoneinfo, without the moments that are not later than the one before. Apia left
    # out a whole day. Two of three begin close to a change of the clock, some at a time that comes twice.
    utc = datetime.timezone.utc
    changes = {}
    for name in ["Europe/Berlin", "America/New_York", "Australia/Lord_Howe", "America/Sao_Paulo", "Pacific/Apia"]:
        z = zoneinfo.ZoneInfo(name)
        hours = [datetime.datetime(1990, 1, 1, tzinfo=utc) + datetime.timedelta(hours=k) for k in range(0, 46 * 8766, 24)]
        changes[name] = [t for t, u in zip(hours, hours[1:]) if t.astimezone(z).utcoffset() != u.astimezone(z).utcoffset()]
    for _ in range(3000):
        name = rnd.choice(list(changes))
        z = zoneinfo.ZoneInfo(name)
        if rnd.random() < .7:
            start = rnd.choice(changes[name]) + datetime.timedelta(minutes=30 * rnd.randrange(-96, 97))
        else:
            start = datetime.datetime(rnd.randrange(1990, 2036), 1, 1, tzinfo=utc) + datetime.timedelta(minutes=rnd.randrange(525600))
        first = start.astimezone(z).replace(tzinfo=None, fold=0)
        unit = rnd.choice(["DAILY", "DAILY", "WEEKLY", "MONTHLY", "HOURLY", "MINUTELY"])
        rule = f"FREQ={unit};INTERVAL={rnd.choice([1, 1, 2, 7]) if unit != 'MINUTELY' else rnd.choice([10, 30, 45, 60])}"
        if rnd.random() < .4:
            hours = [rnd.randrange(5) for _ in range(rnd.randrange(1, 6))]
            rule += ";BYHOUR=" + ",".join(map(str, hours)) + rnd.choice(["", ";BYMINUTE=0,30,30", f";BYMINUTE={first.minute}"])
        try:
            walls = in_time(lambda: [t for t, _ in zip(dr.rrulestr(rule, dtstart=first), range(120))])
        except ValueError:
            continue
        if not walls:
            continue
        end, most, more = None, 26, ""
        if rnd.random() < .3:
            most = rnd.randrange(1, 20)
            more = f";COUNT={most}"
        elif rnd.random() < .5:
            end = start + (walls[rnd.randrange(min(len(walls), 20))] - first) + datetime.timedelta(minutes=30 * rnd.randrange(-3, 4))
            more = f";UNTIL={end:%Y%m%dT%H%M%SZ}"
        want, last = [], int(start.timestamp()) - 1
        for t in walls:
            t = int(start.timestamp()) if t == first else int(t.replace(tzinfo=z).timestamp())
            if last < t and (end is None or t <= end.timestamp()):
                want.append(t)
                last = t
        want = want[:min(26, most)]
        if end is None and len(want) < min(26, most):
            continue
        same("times", rule + more, f"{int(start.timestamp())} {name}", " ".join(map(str, want)))
    # These never fit, and that has to be found out quickly.
    for rule in ["FREQ=SECONDLY;INTERVAL=60;BYSECOND=5", "FREQ=MINUTELY;INTERVAL=1440;BYHOUR=5", "FREQ=HOURLY;INTERVAL=12;BYHOUR=1,2,3", "FREQ=SECONDLY;BYMONTH=1;BYSETPOS=2", "FREQ=MINUTELY;BYMONTH=2,3;BYSETPOS=3,-4", "FREQ=DAILY;BYHOUR=1,2;BYSETPOS=3",
                 "FREQ=SECONDLY;BYMONTH=2;BYMONTHDAY=30", "FREQ=YEARLY;BYMONTH=2;BYMONTHDAY=30", "FREQ=MONTHLY;BYMONTHDAY=31;BYMONTH=4,6", "FREQ=SECONDLY;INTERVAL=999999;BYMONTH=2;BYMONTHDAY=30"]:
        same("times", rule, "0", "")
    for bad in ["", "FREQ=", "FREQ=DAILY;", "INTERVAL=2", "FREQ=DAILY;FREQ=DAILY", "FREQ=DAILY;INTERVAL=0", "FREQ=DAILY;INTERVAL=1,2", "FREQ=DAILY;COUNT=2;UNTIL=20300101", "FREQ=WEEKLY;BYMONTHDAY=1", "FREQ=DAILY;BYYEARDAY=1",
                "FREQ=MONTHLY;BYWEEKNO=1", "FREQ=DAILY;BYDAY=1MO", "FREQ=YEARLY;BYWEEKNO=1;BYDAY=1MO", "FREQ=DAILY;BYSETPOS=1", "FREQ=DAILY;BYHOUR=24", "FREQ=DAILY;BYDAY=MO,", "FREQ=DAILY;BYDAY=,MO", "FREQ=DAILY;BYDAY=XX", "FREQ=DAILY;X=1",
                "FREQ=DAILY;UNTIL=20300230", "FREQ=DAILY;UNTIL=20300101T250000", "FREQ=DAILY;UNTIL=2030", "FREQ=DAILY;;COUNT=1", "FREQ=YEARLY;BYDAY=54MO", "FREQ=YEARLY;BYMONTH=-1", "FREQ=YEARLY;BYMONTH=1 ", "FREQ DAILY", "=", "FREQ=DAILY;WKST=1MO", "FREQ=YEARLY;BYMONTHDAY=0"]:
        same("times", bad, "0", lambda answer, bad=bad: answer.startswith("wrong") and 0 <= int(answer.split()[1]) <= len(bad) if bad != "FREQ=DAILY;" else True)
    for _ in range(4000):
        # Any text is a rule or refused.
        s = "".join(rnd.choice(["FREQ=", "DAILY", "WEEKLY", ";", ",", "=", "BYDAY=", "MO", "-1", "2", "COUNT=", "UNTIL=", "20300101", "T", "Z", "\u00e9", "BYHOUR=", "99999999999999999999"]) for _ in range(rnd.randrange(12)))
        same("read", s, "", lambda answer: answer in ("ok", "wrong"))


# ----- Damaged and long inputs, for all readers -----

def damaged(rnd):
    from damaged_test import run
    run(rnd, same, sys.argv[2], [x.encode() for x in PROTO.values()], fault("the files of time zones"))


def main():
    if sys.argv[1:] == ["--peers"]:
        faults = [why for peer in PEERS if (why := fault(peer))]
        print("\n".join(faults) or "all are there")
        sys.exit(1 if faults else 0)
    rnd = random.Random(int(sys.argv[4]) if len(sys.argv) > 4 else 1)
    globals()[sys.argv[1]](rnd)
    finish(sys.argv[2])


if __name__ == "__main__":
    main()
