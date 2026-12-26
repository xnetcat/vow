"""A small compositor for the test of windows by Wayland: python3 wayland.py PLAN PROGRAM ..

It has no screen. It stops with a message when the program breaks a rule of the protocol: numbers of objects with a gap, a picture before
the size is known, a buffer that is not in its memory, pixels that change outside of the damage, a wrong size. A line of the plan says how
many milliseconds to wait after it, and what happens. The names in WITHOUT are parts of the protocol that it does not have. LONGER: the
message about the keyboard says that its file has so many bytes more than it has.
"""

import mmap
import os
import select
import socket
import struct
import subprocess
import sys
import tempfile
import threading
import time

GLOBALS = [
    ("wl_compositor", 5), ("wl_shm", 1), ("wl_seat", 8), ("xdg_wm_base", 5), ("zxdg_decoration_manager_v1", 1), ("wp_viewporter", 1),
    ("wp_fractional_scale_manager_v1", 1), ("wp_cursor_shape_manager_v1", 1), ("wl_data_device_manager", 3),
    ("zwp_text_input_manager_v3", 1), ("wl_output", 4),
]
GLOBALS = [g for g in GLOBALS if g[0] not in os.environ.get("WITHOUT", "").split()]
OFFER = "from another program"

# The part of a German keyboard, with Russian as the second layout, that the tests press.
KEYS = {
    "AE12": (21, "dead_acute, dead_grave", None), "AD01": (24, "q, Q, at, Greek_OMEGA", "Cyrillic_shorti, Cyrillic_SHORTI"),
    "AD03": (26, "e, E, EuroSign, EuroSign", None), "AC01": (38, "a, A, ae, AE", None), "AC03": (40, "d, D, eth, ETH", None),
    "AB03": (54, "c, C, cent, copyright", None), "AB04": (55, "v, V", None), "LFSH": (50, "Shift_L", None), "LCTL": (37, "Control_L", None),
}


def keymap():
    codes = "".join(f"\t<{n}> = {k[0]};\n" for n, k in KEYS.items())
    keys = ""
    for name, (_, first, second) in KEYS.items():
        if second:
            keys += f'\tkey <{name}> {{\n\t\ttype= "FOUR_LEVEL",\n\t\tsymbols[1]= [ {first} ],\n\t\tsymbols[2]= [ {second} ]\n\t}};\n'
        else:
            keys += f"\tkey <{name}> {{\t[ {first} ] }};\n"
    return (
        f'xkb_keymap {{\nxkb_keycodes "(unnamed)" {{\n\tminimum = 8;\n\tmaximum = 255;\n{codes}\tindicator 1 = "Caps Lock";\n}};\n\n'
        'xkb_types "(unnamed)" {\n\ttype "ONE_LEVEL" {\n\t\tmodifiers= none;\n\t\tlevel_name[1]= "Any";\n\t};\n};\n\n'
        'xkb_compatibility "(unnamed)" {\n\tinterpret Any+AnyOf(all) { action= SetMods(modifiers=modMapMods,clearLocks); };\n};\n\n'
        f'xkb_symbols "(unnamed)" {{\n\tname[1]="German";\n\tname[2]="Russian";\n\n{keys}\tmodifier_map Control {{ <LCTL> }};\n}};\n\n}};\n\0'
    ).encode()


def numbers(*all):
    return struct.pack(f"<{len(all)}I", *[x & 0xFFFFFFFF for x in all])


def string(s):
    b = s.encode() + b"\0"
    return numbers(len(b)) + b + b"\0" * (-len(b) % 4)


class Args:
    def __init__(self, data):
        self.data, self.at = data, 0

    def n(self):
        self.at += 4
        return struct.unpack_from("<i", self.data, self.at - 4)[0]

    def s(self):
        size = self.n()
        b = self.data[self.at : self.at + size]
        self.at += size + 3 & ~3
        check(b.endswith(b"\0"), "a string without an end")
        return b[:-1].decode()


def check(ok, what):
    if not ok:
        print("wrong:", what)
        program.kill()
        sys.exit(3)


objects, last, serial = {1: "wl_display"}, 1, 100
files, pools, buffers, state = [], {}, {}, {}
window = configured = destination = source = shown = None
hold, held, now_wanted, pictures = False, [], (0, 0), 0
offers = 0xFF000000
# How the other program gives its text, the questions whether the program is there, the answers, and the pipe of an old question.
gives, pings, pongs, old = "", 0, 0, None


def new(i, kind):
    global last
    check(i == last + 1, f"object {i} ({kind}) after {last}")
    last, objects[i] = i, kind


def find(kind):
    return max((i for i, k in objects.items() if k == kind), default=0)


def next_serial():
    global serial
    serial += 1
    return serial


def tell(i, op, body=b"", file=None):
    m = struct.pack("<IHH", i, op, 8 + len(body)) + body
    try:
        if file is None:
            # Two parts, as a slow connection may bring them.
            link.sendall(m[:5])
            link.sendall(m[5:])
        else:
            socket.send_fds(link, [m], [file])
    except (BrokenPipeError, ConnectionResetError):
        pass


def send_keymap(i):
    with tempfile.TemporaryFile() as f:
        f.write(keymap())
        f.flush()
        tell(i, 0, numbers(1, len(keymap()) + int(os.environ.get("LONGER", 0))), f.fileno())


def give(file):
    """The other program writes its text: at once, a byte now and then, or so many MiB."""
    try:
        if not gives:
            os.write(file, OFFER.encode())
        elif gives == "drips":
            while True:
                os.write(file, b"x")
                time.sleep(0.2)
        else:
            for _ in range(int(gives) * 16):
                part = b"y" * 65536
                while part:
                    part = part[os.write(file, part) :]
            print("all was taken")
    except BrokenPipeError:
        print("nobody reads any more")
    os.close(file)


def ask_for(i):
    start, end = os.pipe()
    tell(i, 1, string("UTF8_STRING"), end)
    os.close(end)
    return start


def first_source():
    return min(i for i, k in objects.items() if k == "source")


def configure(wide, high):
    global now_wanted
    # More than that does not fit into the memory of the pictures.
    now_wanted = (min(wide, 16383), min(high, 16383))
    tell(find("xdg_toplevel"), 0, numbers(wide, high, 4, 4))
    tell(find("xdg_surface"), 0, numbers(next_serial()))


def commit(i):
    global shown, pictures
    if i != window:
        return
    if not configured:
        check("buffer" not in state.get(i, {}), "a picture before the size is known")
        return configure(420, 400)
    now = state.pop(i, {})
    b = now.get("buffer")
    if not b:
        return
    check(objects.get(b) == "buffer", "a buffer that is gone")
    memory, at, w, h = buffers[b]
    x, y, dw, dh = now.get("damage", (0, 0, 0, 0))
    check(x >= 0 and y >= 0 and x + dw <= w and y + dh <= h, "damage outside of the picture")
    pixels, row = memory[at : at + w * h * 4], w * 4
    if shown and shown[1:] == (w, h):
        old = shown[0]
        for r in range(h):
            a, b2 = r * row, (r + 1) * row
            left, right = (a + x * 4, a + (x + dw) * 4) if y <= r < y + dh else (b2, b2)
            check(old[a:left] == pixels[a:left] and old[right:b2] == pixels[right:b2], f"row {r} changes outside of the damage")
    else:
        check((dw, dh) == (w, h), "another size without damage")
    shown = (pixels, w, h)
    check(not destination or destination == now_wanted, f"the size {destination} for {now_wanted}")
    pictures += 1
    held.append(b) if hold else tell(b, 0)


def request(i, op, a):
    global window, configured, destination, source, pongs
    kind = objects.get(i)
    check(kind, f"a request to {i}, which is not there")
    call = (kind, op)
    if call == ("wl_display", 0):
        done = a.n()
        new(done, "callback")
        tell(done, 0, numbers(0))
        tell(1, 1, numbers(done))
    elif call == ("wl_display", 1):
        registry = a.n()
        new(registry, "registry")
        for n, (name, version) in enumerate(GLOBALS):
            tell(registry, 0, numbers(n) + string(name) + numbers(version))
    elif call == ("registry", 0):
        name, version = GLOBALS[a.n()]
        check(a.s() == name and 1 <= a.n() <= version, f"a wrong name or version for {name}")
        n = a.n()
        new(n, name)
        if name == "wl_seat":
            tell(n, 0, numbers(3))
            tell(n, 1, string("seat0"))
        if name == "wl_shm":
            tell(n, 0, numbers(0))
            tell(n, 0, numbers(1))
    elif call == ("wl_compositor", 0):
        new(a.n(), "surface")
    elif call == ("wl_shm", 0):
        n, size, file = a.n(), a.n(), files.pop(0)
        new(n, "pool")
        check(os.fstat(file).st_size >= size, "a file that is too small")
        pools[n] = mmap.mmap(file, size, prot=mmap.PROT_READ)
        os.close(file)
    elif call == ("pool", 0):
        n, at, w, h, row, form = (a.n() for _ in range(6))
        new(n, "buffer")
        check(form in (0, 1) and row == w * 4 and at + row * h <= len(pools[i]), "a buffer outside of its memory")
        buffers[n] = (pools[i], at, w, h)
    elif call in (("pool", 1), ("buffer", 0)):
        objects[i] = "gone"
    elif call == ("surface", 1):
        state.setdefault(i, {})["buffer"] = a.n()
    elif call == ("surface", 9):
        state.setdefault(i, {})["damage"] = tuple(a.n() for _ in range(4))
    elif call == ("surface", 6):
        commit(i)
    elif call == ("xdg_wm_base", 2):
        n, window = a.n(), a.n()
        new(n, "xdg_surface")
    elif call == ("xdg_wm_base", 3):
        pongs += 1
        print("pong")
    elif call == ("xdg_surface", 1):
        new(a.n(), "xdg_toplevel")
    elif call == ("xdg_surface", 4):
        configured = a.n()
        check(100 < configured <= serial, "a size that nobody has asked for")
    elif call == ("xdg_toplevel", 2):
        print("title", a.s())
    elif call in (("xdg_toplevel", 3), ("xdg_toplevel", 8)):
        pass
    elif call == ("zxdg_decoration_manager_v1", 1):
        new(a.n(), "decoration")
    elif call == ("decoration", 1):
        check(a.n() == 2, "the program draws its own title bar")
        tell(i, 0, numbers(2))
    elif call == ("wp_viewporter", 1):
        new(a.n(), "viewport")
    elif call == ("viewport", 2):
        destination = (a.n(), a.n())
    elif call == ("wp_fractional_scale_manager_v1", 1):
        n = a.n()
        new(n, "fraction")
        tell(n, 0, numbers(120))
    elif call == ("wp_cursor_shape_manager_v1", 1):
        new(a.n(), "shape")
    elif call == ("shape", 1):
        print("shape", (a.n(), a.n())[1])
    elif call == ("wl_seat", 0):
        new(a.n(), "pointer")
    elif call == ("pointer", 0):
        print("cursor", objects.get((a.n(), a.n())[1]))
    elif call == ("wl_seat", 1):
        n = a.n()
        new(n, "keyboard")
        send_keymap(n)
        tell(n, 5, numbers(20, 200))
    elif call == ("wl_data_device_manager", 0):
        new(a.n(), "source")
    elif call == ("wl_data_device_manager", 1):
        new(a.n(), "device")
    elif call == ("source", 0):
        a.s()
    elif call == ("device", 1):
        source = a.n()
        check(objects.get(source) == "source" and 100 < a.n() <= serial, "a clipboard without a press")
    elif call == ("offer", 1):
        check(a.s() == "text/plain;charset=utf-8", "a kind of text that was not offered")
        threading.Thread(target=give, args=(files.pop(0),), daemon=True).start()
    elif call == ("offer", 2):
        objects[i] = "gone"
    elif call == ("source", 1):
        check(i != source, "the clipboard is given up")
        objects[i] = "gone"
        tell(1, 1, numbers(i))
    elif call == ("zwp_text_input_manager_v3", 1):
        new(a.n(), "input")
    elif call in (("input", 1), ("input", 2)):
        print("input method", "on" if op == 1 else "off")
    elif call in (("input", 6), ("input", 7)):
        pass
    else:
        check(False, f"request {op} to {kind}")


def announce(*kinds):
    global offers
    # Numbers from here on are those of the compositor.
    offers += 1
    objects[offers] = "offer"
    tell(find("device"), 0, numbers(offers))
    for kind in kinds:
        tell(offers, 0, string(kind))
    return offers


def happen(line):
    global hold, source, pictures, gives, pings, old
    what, _, rest = line.partition(" ")
    n = [int(x) for x in rest.split()] if rest.replace(" ", "").isdigit() else []
    pointer, keys, time_ = find("pointer"), find("keyboard"), int(time.time() * 1000) & 0x7FFFFFFF
    if what == "enter":
        tell(pointer, 0, numbers(next_serial(), window, n[0] * 256, n[1] * 256))
    elif what == "leave":
        tell(pointer, 1, numbers(next_serial(), window))
    elif what == "move":
        tell(pointer, 2, numbers(time_, n[0] * 256, n[1] * 256))
    elif what == "press":
        tell(pointer, 3, numbers(next_serial(), time_, 272, 1))
        tell(pointer, 3, numbers(next_serial(), time_ + 1, 272, 0))
    elif what == "focus":
        tell(keys, 1, numbers(next_serial(), window, 0))
        if find("input"):
            tell(find("input"), 0, numbers(window))
    elif what == "down":
        tell(keys, 3, numbers(next_serial(), time_, KEYS[rest][0] - 8, 1))
    elif what == "up":
        tell(keys, 3, numbers(next_serial(), time_, KEYS[rest][0] - 8, 0))
    elif what == "key":
        happen(f"down {rest}")
        happen(f"up {rest}")
    elif what == "hold":
        tell(keys, 4, numbers(next_serial(), n[0], 0, 0, n[1]))
    elif what == "size":
        configure(*n)
    elif what == "scale":
        tell(find("fraction"), 0, numbers(n[0]))
    elif what == "is":
        check(shown[1:] == tuple(n), f"the picture has the size {shown[1:]} instead of {n}")
    elif what == "ping":
        pings += 1
        tell(find("xdg_wm_base"), 0, numbers(next_serial()))
    elif what == "answers":
        check(pings == pongs, f"{pongs} answers to {pings} questions")
    elif what == "keymaps":
        for _ in range(n[0]):
            send_keymap(keys)
    elif what == "strays":
        for _ in range(n[0]):
            os.close(ask_for(first_source()))
    elif what == "files":
        count = len(os.listdir(f"/proc/{program.pid}/fd"))
        check(count < n[0], f"{count} files are open")
    elif what == "gives":
        gives = rest
    elif what == "keep":
        hold = True
    elif what == "give":
        # The program has two pictures and must not touch those that are read.
        check(len(held) == 2, f"{len(held)} pictures instead of 2")
        hold, pictures = False, 0
        while held:
            tell(held.pop(), 0)
    elif what == "more":
        check(pictures > 0, "the picture that waited does not come")
    elif what == "work":
        tell(find("input"), 2, string(rest) + numbers(len(rest.encode()), len(rest.encode())))
        tell(find("input"), 5, numbers(1))
    elif what == "text":
        tell(find("input"), 3, string(rest))
        tell(find("input"), 5, numbers(1))
    elif what == "offer":
        tell(find("device"), 5, numbers(announce("text/html", "text/plain;charset=utf-8")))
        if source:
            tell(source, 2)
            source = None
    elif what == "drag":
        # Something passes over the window: that is not the clipboard.
        offer = announce("text/plain")
        objects[offer] = "what is dragged"
        tell(find("device"), 1, numbers(next_serial(), window, 0, 0, offer))
        tell(find("device"), 2)
    elif what == "take":
        with os.fdopen(ask_for(source)) as f:
            print("copied", f.read())
    elif what == "early":
        # The program has copied another text and does not know yet that this one is gone.
        old = ask_for(first_source())
    elif what == "replaced":
        tell(first_source(), 2)
    elif what == "late":
        with os.fdopen(old) as f:
            print("before", f.read())
    elif what == "close":
        tell(find("xdg_toplevel"), 1)
    elif what == "die":
        link.close()
        print("exit", program.wait(10))
        sys.exit(0)
    else:
        check(False, f"line {line!r} of the plan")


with open(sys.argv[1], encoding="utf-8") as f:
    plan = f.read().splitlines()
sys.stdout.reconfigure(encoding="utf-8", line_buffering=True)
folder = tempfile.TemporaryDirectory()
server = socket.socket(socket.AF_UNIX)
server.bind(f"{folder.name}/wayland-9")
server.listen(1)
program = subprocess.Popen(sys.argv[2:], env={**os.environ, "XDG_RUNTIME_DIR": folder.name, "WAYLAND_DISPLAY": "wayland-9"})
server.settimeout(20)
link, _ = server.accept()
got, due = b"", time.monotonic() + 1
while True:
    ready, _, _ = select.select([link], [], [], max(0, due - time.monotonic()))
    if ready:
        try:
            data, more, _, _ = socket.recv_fds(link, 65536, 16)
        except ConnectionResetError:
            break
        if not data:
            break
        got += data
        files += more
        while len(got) >= 8:
            i, op, size = struct.unpack_from("<IHH", got)
            check(size >= 8 and size % 4 == 0, "a message with a wrong length")
            if len(got) < size:
                break
            body, got = got[8:size], got[size:]
            request(i, op, Args(body))
    elif plan:
        ms, _, line = plan.pop(0).partition(" ")
        happen(line)
        # After the last line the window closes, which takes as long as it does on a machine that is busy.
        due = time.monotonic() + (int(ms) / 1000 if plan else 20)
    else:
        check(False, "the window does not close")
print("exit", program.wait(10))
