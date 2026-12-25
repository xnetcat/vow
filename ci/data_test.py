#!/usr/bin/env python3
"""Compares modules of the library with Python, which has the same thing in its own library, or with a program that has it.

    python3 ci/data_test.py MODULE PROGRAM [--seed N]

PROGRAM is crates/cli/tests/std/peer/MODULE.vow, built. For each MODULE there is a function below. A module of Python that is not installed is
named, and what needs it is left out."""
import random
import re
import subprocess
import sys

cases = []


def same(op, a, b, want):
    """`want`: the answer, or a function that says whether an answer is right."""
    code = [x.encode() if isinstance(x, str) else bytes(x) for x in (a, b)]
    cases.append((op, *code, want))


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
                print(f"{op} {a[:300]} {b[:300]}\n  got  {answer[:600]}\n  want {'' if callable(want) else want[:600]}")
    print(f"{len(cases)} cases, {wrong} wrong")
    sys.exit(1 if wrong else 0)


# ----- std/zone.vow -----

def zone_changes(name):
    """The times at which the offset or the name of a zone changes: a search in steps of a week."""
    import datetime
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


def zone(rnd):
    import datetime
    import multiprocessing
    import os
    import zoneinfo
    root = "/usr/share/zoneinfo"
    if not os.path.isdir(root):
        sys.exit(print("left out: this system has no files of time zones"))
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
    for name, at in zip(seen.values(), all_changes):
        z = zoneinfo.ZoneInfo(name)
        times = sorted({t + d for t in at for d in (-1, 0, 1)} | {rnd.randint(low, high) for _ in range(20)})
        answers = [kind(z, t) for t in times]
        words = " ".join(map(str, times))
        same("kind", name, words, lambda got, answers=answers: [(int(a), b) for a, b in zip(got.split()[::3], got.split()[1::3])] == answers)
        shown = sorted({t + kind(z, t + e)[0] + d for t in at for e in (-1, 0) for d in (-1, 0, 1, -1800, 1800)})
        same("local", name, " ".join(map(str, shown)), "".join(told(z, t) for t in shown))
        after = [t for t in at if t > 0]
        if after:
            # Each change of the file is found from the one before. A file can have changes of which none of both sees something.
            same("next", name, " ".join(str(t - 1) for t in after), " ".join(map(str, after)) + " ")
    # The table in the compiler is right from some day in the past on.
    now = 1_850_000_000
    for name in names:
        # Their files say on which days Ramadan begins until 2086, which is no rule.
        if name in ("Asia/Gaza", "Asia/Hebron"):
            continue
        z = zoneinfo.ZoneInfo(name)
        days = [rnd.randint(-1_000_000_000, high) for _ in range(300)]
        want = [str(kind(z, t)[0]) for t in days]
        same("today", name, " ".join(map(str, days)), lambda got, want=want, days=days: len(got.split()) == len(want) and all(g == w or g == "1" and t < now for g, w, t in zip(got.split(), want, days)))
    for bad in ["", "A", "AB3", "ABC", "ABC3DEF,", "ABC3DEF,M3.2.0", "ABC3DEF,M13.2.0,M1.1.1", "ABC3DEF,M3.2.0,M11.1.0x", "ABC168", "ABC3:60",
                "<AB>3", "<ABC3", "ABC3DEF,J0,J3", "ABC3DEF,366,3", "ABC3DEF,M3.6.0,M1.1.1", "ABC3DEF,M3.1.7,M1.1.1"]:
        same("rule", bad, "0", "broken")


# ----- std/dates.vow -----

def dates(rnd):
    import calendar
    import datetime
    import zoneinfo
    import os
    epoch = datetime.datetime(1970, 1, 1, tzinfo=datetime.timezone.utc)
    parts = ["%Y", "%y", "%m", "%B", "%b", "%d", "%j", "%H", "%I", "%p", "%M", "%S", "%f", "%A", "%a", "%u", "%w", "%G", "%V", "%U", "%W", "%z",
             "%:z", "%%", "%-d", "%-m", "%-H", "%-I", "%-j", "%e", "%F", "%T", "%R", "%D", " ", "-", "/", "x%", "%Q", "%-", "\u00e9", "%_d", "%s", "%n%t"]
    low = int((datetime.datetime(1000, 1, 1, tzinfo=datetime.timezone.utc) - epoch).total_seconds())
    high = int((datetime.datetime(9999, 12, 30, tzinfo=datetime.timezone.utc) - epoch).total_seconds())

    def moment():
        t, us, off = rnd.randint(low + 90000, high), rnd.choice([0, rnd.randrange(10**6)]), rnd.choice([0, 0, rnd.randint(-1439, 1439)])
        d = (epoch + datetime.timedelta(seconds=t, microseconds=us)).astimezone(datetime.timezone(datetime.timedelta(minutes=off)))
        return t, us, off, d

    def written(d, t, pattern):
        """C has no `%s` for a moment elsewhere, and leaves codes that it does not know in its own way."""
        out, rest = "", list(pattern)
        for p in pattern:
            if p in (" ", "-", "/", "\u00e9", "x%", "%Q", "%-"):
                out += p
            elif p == "%s":
                out += str(t)
            else:
                out += d.strftime(p)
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
        s = d.strftime(pattern.replace("%:z", "%z") if rnd.random() < 0.5 else pattern)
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

    if os.path.isdir("/usr/share/zoneinfo"):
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
    for text in ["", "-", "1", "1x", "h", "1h1h", "1m1h", "1.h", ".5h", "1 h", "106752d", "9223372036854775808ns", "1us1ms", "--1s"]:
        same("duration", text, "", "none")
    for text, want in {"106751d23h47m16.854775807s": "106751d23h47m16.854775807s", "90m": "1h30m", "1500ms": "1.5s", "1500us": "1.5ms", "0s": "0s", "36h": "1d12h", "60s": "1m"}.items():
        same("duration", text, "", lambda got, w=want: got.split()[1:2] == [w])


# ----- std/cron.vow -----

def cron(rnd):
    """A search over all minutes after a moment. What each one is due for is said as in the first lines of std/cron.vow."""
    import datetime
    import os
    import zoneinfo
    if not os.path.isdir("/usr/share/zoneinfo"):
        sys.exit(print("left out: this system has no files of time zones"))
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
    import os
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


def main():
    rnd = random.Random(int(sys.argv[4]) if len(sys.argv) > 4 else 1)
    globals()[sys.argv[1]](rnd)
    finish(sys.argv[2])


if __name__ == "__main__":
    main()
