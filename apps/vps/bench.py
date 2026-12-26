"""vps against ps of procps-ng: the processes that the machine has at the moment. They change, so the outputs do, too."""


def tables(b):
    rows = []
    for what, args in [
        ("all, with their users and memory", ["aux"]),
        ("all, with their parents", ["-ef"]),
        ("only the names", ["-e"]),
        ("a tree", ["axf"]),
        ("the largest first", ["-eo", "pid,rss,args", "--sort=-rss"]),
        ("one process", ["-p", "1", "-f"]),
    ]:
        rows.append((f"`{' '.join(args)}`<br>{what}", {"vps": [b.tool("vps"), *args], "ps": ["ps", *args]}))
    yield "The processes of this machine", rows
