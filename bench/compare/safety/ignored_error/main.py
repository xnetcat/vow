f = open("/dev/full", "wb", buffering=0)
f.write(b"data")
print("saved")
