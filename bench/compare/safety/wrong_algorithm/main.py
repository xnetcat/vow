import sys


def clamp(n, x):
    r = 0 if x < 0 else x if x < n else n
    assert 0 <= r < n  # specification
    return r


print(clamp(4, len(sys.argv) + 8))
