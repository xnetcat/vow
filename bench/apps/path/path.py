# Shortest paths on a 1500x1500 grid from its first cell (Dijkstra, binary heap).
# Entering a cell costs 1 to 9. A cell can be in the heap several times; stale entries
# are skipped when they come out.
# Prints four distances, the largest distance and a checksum of all of them.

W = 1500
CELLS = W * W

# The heap is two parallel lists: the distances and the cell numbers.


def push(hd, hv, d, v):
    i = len(hd)
    hd.append(d)
    hv.append(v)
    while i > 0:
        up = (i - 1) >> 1
        pd = hd[up]
        if d >= pd:
            break
        hd[i] = pd
        hv[i] = hv[up]
        i = up
    hd[i] = d
    hv[i] = v


# Removes the first entry.
def pop(hd, hv):
    d = hd.pop()
    v = hv.pop()
    n = len(hd)
    if n == 0:
        return
    i = 0
    while True:
        l = i + i + 1
        if l >= n:
            break
        if l + 1 < n and hd[l + 1] < hd[l]:
            l += 1
        if hd[l] >= d:
            break
        hd[i] = hd[l]
        hv[i] = hv[l]
        i = l
    hd[i] = d
    hv[i] = v


def main():
    cost = bytearray(CELLS)
    x = 3
    for i in range(CELLS):
        x = (x * 1366 + 150889) % 714025
        cost[i] = 1 + x // 11 % 9
    dist = [1000000000] * CELLS
    dist[0] = 0
    hd, hv = [0], [0]
    settled = 0

    while settled < CELLS and hd:
        d = hd[0]
        v = hv[0]
        pop(hd, hv)
        if dist[v] < d:
            continue
        col = v % W
        for ok, u in (
            (col > 0, v - 1),
            (col < W - 1, v + 1),
            (v >= W, v - W),
            (v < CELLS - W, v + W),
        ):
            if ok:
                nd = d + cost[u]
                if nd < dist[u]:
                    dist[u] = nd
                    push(hd, hv, nd, u)
        settled += 1

    print(dist[1499], dist[1125750], dist[2248500], dist[2249999], sep="\n")
    largest, h = 0, 7
    for d in dist:
        if largest < d:
            largest = d
        h = (h * 31 + d) % 1000003
    print(largest, h, sep="\n")


main()
