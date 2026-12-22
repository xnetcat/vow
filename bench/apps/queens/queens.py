# The number of ways to place n queens on an n x n board, by backtracking.
# Prints the count for every size from 4 to 13.


def main():
    cols = bytearray(13)
    up = bytearray(25)
    down = bytearray(25)

    def place(n, row, count):
        if row == n:
            return count + 1
        for c in range(n):
            if cols[c] or up[row + c] or down[row - c + 12]:
                continue
            cols[c] = up[row + c] = down[row - c + 12] = 1
            count = place(n, row + 1, count)
            cols[c] = up[row + c] = down[row - c + 12] = 0
        return count

    for n in range(4, 14):
        print(place(n, 0, 0))


main()
