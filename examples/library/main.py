# python3 main.py ./libseries.so      (or ./libseries.dylib, or .\series.dll)
import ctypes
import sys
from ctypes import POINTER, byref, c_char_p, c_double, c_size_t, c_void_p

lib = ctypes.CDLL(sys.argv[1])
free = ctypes.CDLL("ucrtbase" if sys.platform == "win32" else None).free
free.argtypes = [c_void_p]


def function(name, result, *params):
    f = getattr(lib, name)
    f.restype, f.argtypes = result, params
    return f


new = function("series_new", c_void_p, c_char_p, c_size_t)
add = function("series_add", c_void_p, c_void_p, c_double)
mean = function("series_mean", c_double, c_void_p)
report = function("series_report", c_void_p, c_void_p, POINTER(c_size_t))
drop = function("series_drop", None, c_void_p)

s = new(b"speed", 5)
for i in range(1, 5):
    s = add(s, 2.5 * i)
size = c_size_t()
text = report(s, byref(size))
print(ctypes.string_at(text, size.value).decode())
print(f"mean {mean(s):.2f}")
free(text)
drop(s)
