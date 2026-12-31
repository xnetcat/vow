// For a program of C on Windows, whose C library would write `\r\n` for each `\n`.
#include <fcntl.h>
#include <io.h>
__attribute__((constructor)) static void binary(void) { _setmode(1, _O_BINARY); }
