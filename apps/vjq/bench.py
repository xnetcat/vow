"""vjq against jq, with the records of generate.py: one on each line, and all in one list."""
FILTERS = [
    ("lines", ["-c", "."], "read and written"),
    ("lines", ["-r", ".actor.login"], "one member"),
    ("lines", ["-c", "select(.score > 50) | {id, title}"], "some records"),
    ("lines", ["-r", 'select(.tags | contains(["story"])) | .title | ascii_upcase'], "a test on a list"),
    ("lines", ["-r", '"\\(.id): \\(.title | gsub("[aeiou]"; "*"))"'], "text put together, and replaced"),
    ("lines", ["-c", ".stats.stars += 1 | del(.tags)"], "changed"),
    ("lines", ["-n", "-c", "reduce inputs as $r ({}; .[$r.type] += 1)"], "counted by a name"),
    ("list", ["."], "read and written, pretty-printed"),
    ("list", ["map(select(.public)) | length"], "counted"),
    ("list", ["-c", "group_by(.type) | map({type: .[0].type, stars: map(.stats.stars) | add})"], "grouped and added"),
    ("list", ["-c", "sort_by(.created_at) | .[-3:] | map(.id)"], "sorted by a text"),
]


def tables(b):
    size = b.bytes(100_000_000)
    files = {
        "lines": b.data("lines.json", b.script("vjq/generate.py", size, "--lines")),
        "list": b.data("list.json", b.script("vjq/generate.py", size)),
    }
    yield f"{size / 1e6:.0f} MB of JSON", [
        (f"{kind}: `{' '.join(args).replace('|', chr(92) + '|')}`<br>{what}", {
            "vjq": [b.tool("vjq"), *args, files[kind]],
            "jq": ["jq", "-M", *args, files[kind]],
        }) for kind, args, what in FILTERS
    ]
