# A reference cycle is found by the collector, so what leaks is what somebody still holds.
seen = []
total = 0
for _ in range(200):
    a = bytearray(b"\1") * (1 << 20)
    seen.append(a)  # "a cache"
    total += a[0]
print(total)
