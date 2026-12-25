import sys


def depth(n):
    return 0 if n == 0 else 1 + depth(n - 1)


print(depth(len(sys.argv) * 3000000))
