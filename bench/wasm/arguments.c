/* The `main` that the loader in crates/cli/tests/run_wasm.mjs calls, for a program whose own
   takes arguments (to which clang gives this name): they are in the file that std/env.vow
   reads, too, each with a byte 0 behind it. */
#include "libc.h"

int __main_argc_argv(int argc, char **argv);

__attribute__((export_name("main"))) int start(void) {
  static char text[4096], *argv[64];
  int argc = 0, fd = open("/proc/self/cmdline", O_RDONLY);
  ssize_t n = fd < 0 ? 0 : read(fd, text, sizeof text - 1);
  for (ssize_t i = 0; i < n && argc < 63; i += (ssize_t)strlen(text + i) + 1) argv[argc++] = text + i;
  close(fd);
  return __main_argc_argv(argc, argv);
}
