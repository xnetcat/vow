import threading
import time

a, b = threading.Lock(), threading.Lock()


def both(x, y):
    with x:
        time.sleep(0.1)
        with y:
            pass


t = threading.Thread(target=both, args=(b, a))
t.start()
both(a, b)
t.join()
print("done")
