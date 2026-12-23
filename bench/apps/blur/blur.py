# A gray picture of 640x480 bytes, squares with noise, blurred 400 times: each point becomes the
# mean of the nine around it, weighted 1 2 1, 2 4 2, 1 2 1. The points at the edges stay as they are.
# Prints the sum of all points after every quarter of the rounds, and a checksum of the last picture.
# The optional argument is the number of rounds (400 in the other languages).
import sys

W, H = 640, 480


def blur(rows):
    # Each row weighted 1 2 1 across first, then three of them down.
    across = [[p + 2 * q + r for p, q, r in zip(row, row[1:], row[2:])] for row in rows]
    out = [rows[0]]
    for y in range(1, H - 1):
        inner = bytes([(u + 2 * m + d + 8) >> 4 for u, m, d in zip(across[y - 1], across[y], across[y + 1])])
        out.append(rows[y][:1] + inner + rows[y][-1:])
    out.append(rows[-1])
    return out


def main():
    a = bytearray(W * H)
    x = 42
    for i in range(W * H):
        x = (x * 1366 + 150889) % 714025
        a[i] = (i % W // 80 + i // W // 80) % 2 * 160 + x % 64
    rows = [bytes(a[y * W : (y + 1) * W]) for y in range(H)]
    rounds = int(sys.argv[1]) if len(sys.argv) > 1 else 400
    for r in range(1, rounds + 1):
        rows = blur(rows)
        if r % (rounds // 4) == 0:
            print(sum(map(sum, rows)))
    h = 7
    for row in rows:
        for v in row:
            h = (h * 31 + v) % 1000003
    print(h)


main()
