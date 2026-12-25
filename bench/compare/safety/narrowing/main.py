import sys

header = bytearray(1)
header[0] = len(sys.argv) + 299
print(header[0])
