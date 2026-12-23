// Counts the lines, words and bytes of the file named in the first argument. A word is a
// longest run of bytes that are not spaces. The file is read in pieces of 64 KiB.

#include <errno.h>
#include <fcntl.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <unistd.h>

static bool is_space(uint8_t b) { return b == ' ' || (b >= 9 && b < 14); }

int main(int argc, char **argv) {
    static uint8_t buffer[65536];
    int fd = argc > 1 ? open(argv[1], O_RDONLY) : -1;
    if (fd < 0) return 1;
    int64_t lines = 0, words = 0, bytes = 0;
    bool inside = false;
    for (;;) {
        ssize_t count = read(fd, buffer, sizeof buffer);
        if (count < 0 && errno == EINTR) continue;
        if (count < 0) return 1;
        if (count == 0) break;
        for (ssize_t i = 0; i < count; i++) {
            uint8_t b = buffer[i];
            if (is_space(b)) {
                lines += b == '\n';
                inside = false;
            } else {
                words += !inside;
                inside = true;
            }
        }
        bytes += count;
    }
    close(fd);
    printf("%lld\n%lld\n%lld\n", (long long)lines, (long long)words, (long long)bytes);
    return 0;
}
