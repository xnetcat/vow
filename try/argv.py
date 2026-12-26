import sys
print(" ".join(a.encode("utf-8", "surrogatepass").hex() for a in sys.argv[1:]))
