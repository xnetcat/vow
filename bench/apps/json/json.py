# Generates a JSON document of about 5 MB in memory, then 30 times validates it with a
# hand-written recursive parser that counts the values of every kind, the deepest nesting,
# the bytes in strings and the sum of the numbers in hundredths (an exponent is checked
# but not applied). Prints the length and the statistics summed over the passes.
# The optional argument is the number of passes (30 in the other languages).
import sys


def nxt(x):
    return (x * 1366 + 150889) % 714025


# 4 to 11 letters, sometimes with escapes.
def name(s, x):
    y = x
    for _ in range(4 + x % 8):
        s.append(97 + y % 26)
        y //= 3
    if x % 16 == 3:
        s += b'\\n\\"\\u00e9'


def record(s, number, x, y):
    s += b'{"id": %d, "name": "' % number
    name(s, x)
    s += b'", "score": '
    if x % 3 == 0:
        s += b"-"
    s += b'%d.%d%d, "tags": ["' % (x % 1000, y // 10 % 10, y % 10)
    name(s, y)
    s += b'", "'
    name(s, x // 2)
    s += b'"], "active": '
    s += b"true" if y % 2 == 0 else b"false"
    depth = y // 7 % 9
    s += b', "parent": null, "pos": {"x": %d, "y": %d}, "path": [' % (x % 640, -(y % 480))
    s += b"[" * depth + b"%d" % depth + b"]" * depth + b"]}"


def document(records):
    s = bytearray(b"[\n")
    x = 9
    for i in range(records):
        y = nxt(x)
        x = nxt(y)
        if i:
            s += b",\n"
        record(s, i, y, x)
    s += b"\n]\n"
    return bytes(s)


# The statistics: 0 objects, 1 arrays, 2 strings, 3 keys, 4 numbers, 5 true, 6 false,
# 7 null, 8 deepest nesting, 9 sum of the numbers, 10 bytes in strings and keys.
BLANKS = frozenset(b" \n\r\t")
HEX = frozenset(b"0123456789abcdefABCDEF")
ESCAPES = frozenset(b'n"\\/trbf')
DIGITS = frozenset(b"0123456789")


class Invalid(Exception):
    pass


class Parser:
    def __init__(self, s):
        self.s = s
        self.n = len(s)
        self.stats = [0] * 11

    def blanks(self, i):
        s, n = self.s, self.n
        while i < n and s[i] in BLANKS:
            i += 1
        return i

    # A string after its opening quote: the position after it and its length.
    def string(self, start):
        s, n = self.s, self.n
        i = start
        while i < n:
            c = s[i]
            if c == 34:
                return i + 1, i - start
            if c == 92:
                if i + 1 >= n:
                    break
                e = s[i + 1]
                if e == 117:
                    i += 2
                    for _ in range(4):
                        if i >= n or s[i] not in HEX:
                            raise Invalid
                        i += 1
                elif e in ESCAPES:
                    i += 2
                else:
                    break
            elif c < 32:
                break
            else:
                i += 1
        raise Invalid

    # Digits, at least one, as a number.
    def digits(self, start):
        s, n = self.s, self.n
        i, v = start, 0
        while i < n and s[i] in DIGITS:
            v = v * 10 + s[i] - 48
            i += 1
        if i == start:
            raise Invalid
        return i, v

    # A number without its sign, in hundredths.
    def number(self, start):
        s, n = self.s, self.n
        i, v = self.digits(start)
        # A leading zero stands alone.
        if s[start] == 48 and start + 1 < i:
            raise Invalid
        v *= 100
        if i < n and s[i] == 46:
            # the digits after the point, in hundredths
            j = i = i + 1
            unit = 10
            while i < n and s[i] in DIGITS:
                v += unit * (s[i] - 48)
                unit //= 10
                i += 1
            if i == j:
                raise Invalid
        # An optional exponent: checked, not applied.
        if i < n and (s[i] == 101 or s[i] == 69):
            if i + 1 >= n:
                raise Invalid
            i, _ = self.digits(i + (2 if s[i + 1] in (43, 45) else 1))
        return i, v

    def keyword(self, start, w):
        if not self.s.startswith(w, start):
            raise Invalid
        return start + len(w)

    # The value at `start`, which is `depth` levels deep; returns the position after it.
    def value(self, start, depth):
        s, n, st = self.s, self.n, self.stats
        if start >= n:
            raise Invalid
        c = s[start]
        if c == 34:
            i, length = self.string(start + 1)
            st[2] += 1
            st[10] += length
            return i
        if c == 123 or c == 91:
            if depth >= 1000:
                raise Invalid
            is_object = c == 123
            close = 125 if is_object else 93
            st[0 if is_object else 1] += 1
            if st[8] < depth + 1:
                st[8] = depth + 1
            i = self.blanks(start + 1)
            if i < n and s[i] == close:
                return i + 1
            while True:
                if is_object:
                    # a key, its colon and the blanks around it
                    if i >= n or s[i] != 34:
                        raise Invalid
                    i, length = self.string(i + 1)
                    i = self.blanks(i)
                    if i >= n or s[i] != 58:
                        raise Invalid
                    i = self.blanks(i + 1)
                    st[3] += 1
                    st[10] += length
                i = self.blanks(self.value(i, depth + 1))
                if i >= n:
                    raise Invalid
                if s[i] == 44:
                    i = self.blanks(i + 1)
                elif s[i] == close:
                    return i + 1
                else:
                    raise Invalid
        if c == 116:
            st[5] += 1
            return self.keyword(start, b"true")
        if c == 102:
            st[6] += 1
            return self.keyword(start, b"false")
        if c == 110:
            st[7] += 1
            return self.keyword(start, b"null")
        i, v = self.number(start + 1 if c == 45 else start)
        st[4] += 1
        st[9] += -v if c == 45 else v
        return i

    # The whole document: one value and nothing after it.
    def parse(self):
        if self.blanks(self.value(self.blanks(0), 0)) != self.n:
            raise Invalid


def main():
    t = document(20000)
    print(len(t))
    p = Parser(t)
    try:
        for _ in range(int(sys.argv[1]) if len(sys.argv) > 1 else 30):
            p.parse()
    except Invalid:
        print("syntax error")
    for x in p.stats:
        print(x)


main()
