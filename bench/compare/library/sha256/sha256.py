# The same with `hashlib`, which is OpenSSL.
import hashlib

s = b"0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ+/" * 1048576
h = b""
for _ in range(8):
    k = hashlib.sha256(h)
    k.update(s)
    h = k.digest()
print(h.hex())
