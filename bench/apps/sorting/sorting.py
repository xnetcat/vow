# Sorts 300,000 records by two keys: the score, highest first, and then the name.
from typing import NamedTuple


class Person(NamedTuple):
    name: str
    score: int


def nxt(x):
    return (x * 1366 + 150889) % 714025


# A consonant-like letter b..u and one of a..e, for 0 <= k < 100.
SYLLABLES = [chr(98 + k // 5) + chr(97 + k % 5) for k in range(100)]


def name(x):
    rest = x // 100
    return SYLLABLES[x % 100] + SYLLABLES[rest % 100] + SYLLABLES[rest // 100]


def main():
    v = []
    x = 5
    for _ in range(300000):
        y = nxt(x)
        x = nxt(y)
        v.append(Person(name(y), x % 1000))
    v.sort(key=lambda p: (-p.score, p.name))
    for p in (v[0], v[-1]):
        print(p.name, p.score)
    h = 0
    for p in v:
        h = (h * 31 + p.score) & 0x7FFFFFFF
        for c in p.name.encode():
            h = (h * 31 + c) & 0x7FFFFFFF
    print(h)


main()
