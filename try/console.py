# In a console of its own: starts a program beside `run group ..`, listens itself, and writes into a file what was heard.
import ctypes, subprocess, sys, time
out, *cmd = sys.argv[1:]
heard = []
K = ctypes.WINFUNCTYPE(ctypes.c_int, ctypes.c_uint32)
h = K(lambda e: heard.append(e) or 1)
ctypes.windll.kernel32.SetConsoleCtrlHandler(h, 1)
beside = subprocess.Popen([cmd[0], "sleep"])
time.sleep(0.5)
r = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=40)
time.sleep(0.3)
with open(out, "w") as f:
    f.write(f"status {r.returncode} {r.stdout.decode().split(chr(10))} | the console heard {heard} | the program beside: {beside.poll()}")
beside.kill()
