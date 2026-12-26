v = [2, 2, 3, 4]
for x in v:
    if x % 2 == 0:
        v.remove(x)  # all even numbers, is meant
print(v)
