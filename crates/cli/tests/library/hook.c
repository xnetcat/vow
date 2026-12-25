// A shared library that the library in Vow calls, and that calls a function of the program with it.
static long (*hook)(long);
void set_hook(long (*f)(long)) { hook = f; }
long run_hook(long n) { return hook(n); }
void each(int n, void (*step)(int)) { for (int i = 0; i < n; i++) step(i); }
