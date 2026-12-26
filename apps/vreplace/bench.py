"""vreplace against sed and perl: one text through a pipe, and the directories of apps/walk/generate.py in place. sd is not on this machine."""
import os
import subprocess
import sys


def tables(b):
    count = 100_000 * b.size // 100

    def text(path):
        with open(path, "w") as f:
            for i in range(b.bytes(2_000_000)):
                f.write(f"line {i} of the text says that mutex_lock(&zone->lock) has key={i * 7919 % 10007} here\n")

    one = b.data("lines", text)
    rows = []
    for what, args, sed, perl in [
        ("a word that is nowhere", ["mutex_unlock", "x"], "s/mutex_unlock/x/g", "s/mutex_unlock/x/g"),
        ("a word in each line", ["mutex_lock", "spin_lock"], "s/mutex_lock/spin_lock/g", "s/mutex_lock/spin_lock/g"),
        ("groups", [r"(\w+)=(\d+)", "$2:$1"], r"s/(\w+)=([0-9]+)/\2:\1/g", r"s/(\w+)=(\d+)/$2:$1/g"),
        ("ends of lines", [" here$", ""], "s/ here$//", "s/ here$//mg"),
    ]:
        rows.append((f"`{' '.join(args)}`<br>{what}", {
            "vreplace": ["sh", "-c", '"$@" < ' + one, "sh", b.tool("vreplace"), *args],
            "sed": ["sh", "-c", '"$@" < ' + one, "sh", "sed", "-E", sed],
            "perl": ["sh", "-c", '"$@" < ' + one, "sh", "perl", "-0777", "-pe", perl],
        }))
    yield f"A text of {b.bytes(2_000_000):,} lines", rows

    generate = os.path.join(os.path.dirname(__file__), "../walk/generate.py")
    tree = b.data("replace-many", lambda path: subprocess.run([sys.executable, generate, path, str(count)], check=True))
    # Each run changes the word that the one before it left, so that all have the same work. The others get the files that vreplace takes: no
    # binary ones, and none with a dot in front. They run in the directory, since grep compares `.*` with the whole path that it is given.
    find = "grep -rI --exclude='.*' --exclude-dir='.*'"
    turn = f"cd {tree}; if {find} -qm1 mutex_lock *; then a=mutex_lock b=mutex_hold; else a=mutex_hold b=mutex_lock; fi; "
    yield f"A word in a directory with {count:,} files", [("in place", {
        "vreplace": ["sh", "-c", turn + f'exec {b.tool("vreplace")} -I $a $b .'],
        "vreplace --sync": ["sh", "-c", turn + f'exec {b.tool("vreplace")} --sync -I $a $b .'],
        "grep and sed": ["sh", "-c", turn + f"{find} -lZ $a * | xargs -0 sed -i s/$a/$b/g"],
        "grep and perl": ["sh", "-c", turn + f"{find} -lZ $a * | xargs -0 perl -pi -e s/$a/$b/g"],
    })]
