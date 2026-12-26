"""vawk against gawk and mawk: one file of lines with words, the size of a large log."""
import importlib.util
import os


def tables(b):
    # The same file as for vsed.
    spec = importlib.util.spec_from_file_location("vsed_bench", os.path.join(os.path.dirname(__file__), "../vsed/bench.py"))
    other = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(other)
    path = other.words(b)
    rows = []
    for args in (
        ["{ print $1 }"],
        ["{ n += NF } END { print n }"],
        ["/error/"],
        ["{ s += length($0) } END { print s }"],
        ["{ n[$1]++ } END { print length(n) }"],
        ["{ for (i = 1; i <= NF; i++) n[$i]++ } END { print length(n) }"],
        ['{ gsub(/colour/, "color") } 1'],
        ['$3 == "the" { print $1, $2 }'],
        ['{ $2 = "x" } 1'],
        ['{ printf "%s:%d\\n", $1, NR }'],
        ["-F:", "{ print $2 }"],
        ["{ print toupper(substr($0, 1, 10)) }"],
    ):
        shown = " ".join(a if a.startswith("-") else f"'{a}'" for a in args)
        env = ["env", "LC_ALL=C.UTF-8"]
        rows.append((f"`{shown}`".replace("|", "\\|"), {
            "vawk": [b.tool("vawk"), *args, path],
            "gawk": [*env, "gawk", *args, path],
            "mawk": [*env, "mawk", *args, path],
        }))
    yield f"A file of {os.path.getsize(path) / 1e6:.0f} MB with {b.bytes(2_000_000):,} lines", rows
    yield "Without a file", [(f"`'{p}'`", {
        "vawk": [b.tool("vawk"), p],
        "gawk": ["gawk", p],
        "mawk": ["mawk", p],
    }) for p in (
        "BEGIN { for (i = 0; i < 3000000; i++) s += i * 2; print s }",
        "function f(n) { return n < 2 ? n : f(n - 1) + f(n - 2) } BEGIN { print f(27) }",
    )]
