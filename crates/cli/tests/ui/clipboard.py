"""Another program that has the clipboard of an X server: python3 clipboard.py HOW

It writes `ready` when the clipboard is its own, and then answers those who ask for the text, one after the other:
abort: the first gets a part of a text and nothing more, the next `whole`.
silent: nobody gets an answer.
endless: a text without an end.
SIZE: a text of that many bytes in parts, and then `whole`.
`atom NAME` instead asks whether anyone has used the name.
"""

import os
import socket
import struct
import sys

link = socket.socket(socket.AF_UNIX)
link.connect(f"/tmp/.X11-unix/X{os.environ['DISPLAY'].strip(':')}")
link.sendall(struct.pack("<BBHHHHH", 0x6C, 0, 11, 0, 0, 0, 0))
waiting = []


def take(n):
    b = b""
    while len(b) < n:
        more = link.recv(n - len(b))
        if not more:
            sys.exit(0)
        b += more
    return b


def ask(op, detail, body):
    body += b"\0" * (-len(body) % 4)
    link.sendall(struct.pack("<BBH", op, detail, 1 + len(body) // 4) + body)


def event():
    return waiting.pop(0) if waiting else take(32)


def atom(name, new=True):
    ask(16, 0 if new else 1, struct.pack("<HH", len(name), 0) + name.encode())
    while True:
        m = take(32)
        if m[0] == 1:
            return struct.unpack_from("<I", m, 8)[0]
        waiting.append(m)


setup = take(4 * struct.unpack("<H", take(8)[6:8])[0])
vendor = struct.unpack_from("<H", setup, 16)[0] + 3 & ~3
root = struct.unpack_from("<I", setup, 32 + vendor + 8 * setup[21])[0]
window = struct.unpack_from("<I", setup, 4)[0] + 1
how = sys.argv[1]
if how == "atom":
    print(atom(sys.argv[2], new=False) != 0)
    sys.exit(0)
clipboard, incr = atom("CLIPBOARD"), atom("INCR")
ask(1, 0, struct.pack("<IIhhHHHHII", window, root, 0, 0, 1, 1, 0, 1, 0, 0))
ask(22, 0, struct.pack("<III", window, clipboard, 0))
atom("INCR")
print("ready", flush=True)


def put(to, prop, kind, s, wide=8):
    ask(18, 0, struct.pack("<IIIII", to, prop, kind, wide, len(s) * 8 // wide) + s)


def taken(to, prop):
    """Waits until the other one has read the property. False: its window is gone."""
    while True:
        m = event()
        if m[0] & 127 == 17 and struct.unpack_from("<I", m, 8)[0] == to:
            return False
        if m[0] & 127 == 28 and m[16] == 1 and struct.unpack_from("<II", m, 4) == (to, prop):
            return True


first = True
while True:
    m = event()
    if m[0] & 127 != 30:
        continue
    time, _, to, selection, target, prop = struct.unpack_from("<IIIIII", m, 4)
    if how == "silent":
        continue
    told = struct.pack("<BBHIIIII", 31, 0, 0, time, to, selection, target, prop) + b"\0" * 8
    if not first:
        put(to, prop, target, b"whole")
        ask(25, 0, struct.pack("<II", to, 0) + told)
        continue
    first = False
    # Properties, and the end of the window.
    ask(2, 0, struct.pack("<III", to, 2048, 0x400000 | 0x20000))
    put(to, prop, incr, struct.pack("<I", 1000), 32)
    ask(25, 0, struct.pack("<II", to, 0) + told)
    if how == "abort":
        if taken(to, prop):
            put(to, prop, target, b"cut")
        continue
    left = int(how) if how.isdigit() else 1 << 40
    while taken(to, prop):
        put(to, prop, target, b"z" * min(left, 200000))
        if left == 0:
            break
        left -= min(left, 200000)
