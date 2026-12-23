# The Mandelbrot set on 1600x1000 points, with at most 200 iterations.
# Prints how many points are in the set, the sum of all iteration counts, and a checksum
# of them.
# The optional argument is the number of rows (1000 in the other languages).
import sys

WIDTH, LIMIT = 1600, 200


def iterations(cx, cy):
    """How many steps of z = z^2 + c stay within a distance of 2, at most LIMIT."""
    x = y = xx = yy = 0.0
    for n in range(LIMIT):
        y = 2.0 * x * y + cy
        x = xx - yy + cx
        xx = x * x
        yy = y * y
        if xx + yy > 4.0:
            return n
    return LIMIT


def main():
    inside, total, h = 0, 0, 7
    for row in range(int(sys.argv[1]) if len(sys.argv) > 1 else 1000):
        cy = row / 400.0 - 1.25
        for col in range(WIDTH):
            n = iterations(col / 500.0 - 2.2, cy)
            inside += n == LIMIT
            total += n
            h = (h * 31 + n) % 1000003
    print(inside, total, h, sep="\n")


main()
