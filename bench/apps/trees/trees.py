# Binary trees: allocate, walk and free, over and over.
# A leaf is a node without children and an object of its own.


class Tree:
    __slots__ = ("left", "right")

    def __init__(self, left=None, right=None):
        self.left = left
        self.right = right


def make(depth):
    if depth == 0:
        return Tree()
    return Tree(make(depth - 1), make(depth - 1))


def check(t):
    if t.left is None:
        return 1
    return check(t.left) + check(t.right) + 1


def rounds(limit):
    iterations = 65536
    for depth in range(4, limit + 1, 2):
        total = 0
        for _ in range(iterations):
            total += check(make(depth))
        print("trees of depth", depth, total)
        iterations //= 4


def main():
    print("stretch tree of depth 17", check(make(17)))
    long_lived = make(16)
    rounds(16)
    print("long lived tree of depth 16", check(long_lived))


main()
