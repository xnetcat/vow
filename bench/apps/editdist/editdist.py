# Levenshtein distance of two strings of about 10,000 bytes, with a two-row table.
# The second string is the first with random substitutions, deletions and insertions.
# A row holds columns 1..m; column 0 is the row number and lives in a variable.
# Prints both lengths, the distance after every 2,500 rows, and the distance.
# The optional argument is the length of the first string (10000 in the other languages).
import sys

N = int(sys.argv[1]) if len(sys.argv) > 1 else 10000


def nxt(x):
    return (x * 1366 + 150889) % 714025


def letter(x):
    return 97 + x // 7 % 4


def original(n):
    s = bytearray()
    x = 1
    for _ in range(n):
        x = nxt(x)
        s.append(letter(x))
    return bytes(s)


# The same letters, but of 20 one is dropped, one is replaced and one gets a new letter
# behind it.
def mutated(n):
    s = bytearray()
    x, y = 1, 2
    for _ in range(n):
        x = nxt(x)
        y = nxt(y)
        kind = y % 20
        if kind == 0:
            continue
        if kind == 1:
            s.append(letter(y))
        else:
            s.append(letter(x))
            if kind == 2:
                s.append(letter(y))
    return bytes(s)


def distance(a, b):
    m = len(b)
    prev = list(range(1, m + 1))
    cur = [0] * m
    last = m
    for i, c in enumerate(a):
        diag = i
        left = i + 1
        j = 0
        for up, bj in zip(prev, b):
            # min(change, min(up, left) + 1), without two calls per cell
            v = diag if bj == c else diag + 1
            best = up if up < left else left
            if best < v:
                v = best + 1
            cur[j] = left = v
            diag = up
            j += 1
        last = left
        if (i + 1) % 2500 == 0:
            print(last)
        prev, cur = cur, prev
    return last


def main():
    a = original(N)
    b = mutated(N)
    print(len(a), len(b), sep="\n")
    print(distance(a, b))


main()
