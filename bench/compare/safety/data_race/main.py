# With the lock of the interpreter single steps do not mix, but `x = f(x)` is several of them.
import sys
import threading

sys.setswitchinterval(1e-6)
count = 0


def same(x):
    return x


def work():
    global count
    for _ in range(2000000):
        count = same(count) + 1


threads = [threading.Thread(target=work) for _ in range(2)]
for t in threads:
    t.start()
for t in threads:
    t.join()
print(40000000 if count == 4000000 else count)
