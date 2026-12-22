# Game of Life on a 512x512 grid that wraps around, for 200 generations.
# Prints the population every 40 generations and a checksum of the last grid.
# The optional argument is the number of generations (200 in the other languages).
import sys

N = 512
CELLS = N * N


def step(g, h):
    for y in range(N):
        u = (y - 1) % N * N
        m = y * N
        d = (y + 1) % N * N
        up, mid, down = g[u : u + N], g[m : m + N], g[d : d + N]

        # The new value of the cell in column x, whose neighbours are in l and r.
        def cell(l, x, r):
            n = up[l] + up[x] + up[r] + mid[l] + mid[r] + down[l] + down[x] + down[r]
            return 1 if n == 3 else mid[x] if n == 2 else 0

        h[m] = cell(N - 1, 0, 1)
        h[m + N - 1] = cell(N - 2, N - 1, 0)
        # The same rule over the inner columns, without a call per cell.
        for x in range(1, N - 1):
            l = x - 1
            r = x + 1
            n = up[l] + up[x] + up[r] + mid[l] + mid[r] + down[l] + down[x] + down[r]
            h[m + x] = 1 if n == 3 else mid[x] if n == 2 else 0


def main():
    g = bytearray(CELLS)
    h = bytearray(CELLS)
    x = 42
    for i in range(CELLS):
        x = (x * 1366 + 150889) % 714025
        g[i] = x < 200000
    for t in range(1, (int(sys.argv[1]) if len(sys.argv) > 1 else 200) + 1):
        step(g, h)
        g, h = h, g
        if t % 40 == 0:
            print(sum(g))
    total = 7
    for c in g:
        total = (total * 31 + c) % 1000003
    print(total)


main()
