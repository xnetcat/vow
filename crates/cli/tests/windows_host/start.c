// How a program of C starts where `host.c` runs it: what the C library of Microsoft has in `mainCRTStartup`.
int main(int argc, char **argv);
__declspec(dllimport) int *__p___argc(void);
__declspec(dllimport) char ***__p___argv(void);
__declspec(dllimport) void exit(int status);
void mainCRTStartup(void) { exit(main(*__p___argc(), *__p___argv())); }
// A stack of Linux grows wherever it is touched.
__asm__(".globl __chkstk\n__chkstk: ret\n");
