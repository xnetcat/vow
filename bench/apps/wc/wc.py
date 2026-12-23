# Counts the lines, words and bytes of the file named in the first argument. A word is a
# longest run of bytes that are not spaces. The file is read in pieces of 64 KiB, whose
# lines and words the methods of `bytes` count.

import sys


def main():
    lines = words = size = 0
    inside = False
    with open(sys.argv[1], "rb", buffering=0) as file:
        while piece := file.read(65536):
            lines += piece.count(b"\n")
            words += len(piece.split())
            # A word that began in the piece before was counted there.
            if inside and not piece[:1].isspace():
                words -= 1
            inside = not piece[-1:].isspace()
            size += len(piece)
    print(lines, words, size, sep="\n")


main()
