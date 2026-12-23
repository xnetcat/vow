// wc.c with two loops that vectorise: one marks the spaces, the other compares each mark
// with the one before. The counts of a block fit a byte, so that they are added up 32 at a
// time.

#include <errno.h>
#include <fcntl.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <unistd.h>

enum { BLOCK = 128 };

int main(int argc, char **argv) {
    // One byte before the buffer: the mark of the byte before the piece.
    static uint8_t buffer[65536 + BLOCK], marks[1 + 65536 + BLOCK];
    int fd = argc > 1 ? open(argv[1], O_RDONLY) : -1;
    if (fd < 0) return 1;
    int64_t lines = 0, words = 0, bytes = 0;
    marks[0] = 1;
    for (;;) {
        ssize_t count = read(fd, buffer, 65536);
        if (count < 0 && errno == EINTR) continue;
        if (count < 0) return 1;
        if (count == 0) break;
        // What follows the piece in its last block is space, which starts no word.
        memset(buffer + count, ' ', BLOCK);
        for (ssize_t from = 0; from < count; from += BLOCK) {
            uint8_t *restrict m = marks + 1 + from;
            const uint8_t *restrict b = buffer + from;
            uint8_t l = 0, w = 0;
            for (int i = 0; i < BLOCK; i++) {
                m[i] = (b[i] == ' ') | ((uint8_t)(b[i] - 9) < 5);
                l += b[i] == '\n';
            }
            for (int i = 0; i < BLOCK; i++) w += m[i - 1] & (m[i] ^ 1);
            lines += l;
            words += w;
        }
        marks[0] = marks[count];
        bytes += count;
    }
    close(fd);
    printf("%lld\n%lld\n%lld\n", (long long)lines, (long long)words, (long long)bytes);
    return 0;
}
