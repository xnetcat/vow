# A hash map from numbers to numbers: three million updates, three million lookups of which
# half find nothing, half a million removals and a million more updates.


def count(m, x, n):
    get = m.get
    for i in range(n):
        x = (x * 1366 + 150889) % 714025
        k = x % 250000
        m[k] = get(k, 0) + i % 7
    return x


def report(m, total):
    print(total, len(m), sum(k * c for k, c in m.items()), sep="\n")


def main():
    m = {}
    x = count(m, 5, 3000000)
    total = 0
    get = m.get
    for _ in range(3000000):
        x = (x * 1366 + 150889) % 714025
        total += get(x % 500000, 0)
    report(m, total)
    total = 0
    pop = m.pop
    for _ in range(500000):
        x = (x * 1366 + 150889) % 714025
        total += pop(x % 250000, 0)
    report(m, total)
    count(m, x, 1000000)
    report(m, 0)


main()
