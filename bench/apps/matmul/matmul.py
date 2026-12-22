# 400x400 integer matrices in flat arrays: a = (a * b) mod 1009, eight times.
# Prints the trace after every multiplication and a checksum of the final matrix.
# The optional argument is the number of multiplications (8 in the other languages).
import sys

N = 400
CELLS = N * N


def random(x):
    a = [0] * CELLS
    for i in range(CELLS):
        x = (x * 1366 + 150889) % 714025
        a[i] = x % 1009
    return a


def multiply(a, b):
    rows = [b[k : k + N] for k in range(0, CELLS, N)]
    c = []
    for i in range(0, CELLS, N):
        row = [0] * N
        for f, brow in zip(a[i : i + N], rows):
            row = [y + f * x for y, x in zip(row, brow)]
        c += row
    return c


def main():
    b = random(2)
    a = random(1)
    for _ in range(int(sys.argv[1]) if len(sys.argv) > 1 else 8):
        a = [x % 1009 for x in multiply(a, b)]
        print(sum(a[:: N + 1]))
    h = 7
    for x in a:
        h = (h * 31 + x) % 1000003
    print(h)


main()
