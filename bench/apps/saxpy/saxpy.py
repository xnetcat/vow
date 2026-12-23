# y = a x + y on vectors of 4,000 binary32 numbers, 200,000 times, with a small `a` that changes.
# Prints a checksum of y after every quarter of the rounds.
# The optional argument is the number of rounds (200,000 in the other languages).
import sys
from array import array

N = 4000


def random(x):
    v = array("f")
    for _ in range(N):
        x = (x * 1366 + 150889) % 714025
        v.append((x % 2001 - 1000) / 8)
    return v


def main():
    x, y = random(1), random(2)
    rounds = int(sys.argv[1]) if len(sys.argv) > 1 else 200000
    part = rounds // 4
    tenth = array("f", [0.1])[0]
    # A product of two such numbers and a sum of two are rounded to binary32 by the array.
    factors = array("f", [(k - 3) * tenth for k in range(7)])
    for r in range(rounds):
        a = factors[r % 7]
        p = array("f", [a * v for v in x])
        y = array("f", [v + w for v, w in zip(p, y)])
        if r % part == part - 1:
            h = 7
            for v in y:
                h = (h * 31 + int(v * 64) + 1000000) % 1000003
            print(h)


main()
