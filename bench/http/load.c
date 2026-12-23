// Sends requests to a server on 127.0.0.1, one after the other on each connection, and
// checks every answer. `load PORT CONNECTIONS REQUESTS DEPTH`: the connections follow each
// other; DEPTH requests are sent before the first of their answers is read. It prints the
// seconds that passed.

#include <arpa/inet.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <time.h>
#include <unistd.h>

static const char REQUEST[] =
    "GET /hello?name=benchmark HTTP/1.1\r\nHost: 127.0.0.1\r\nUser-Agent: load/1.0\r\nAccept: text/html,application/xhtml+xml\r\n"
    "Accept-Language: en\r\nAccept-Encoding: gzip, deflate\r\nCookie: session=0123456789abcdef; theme=dark\r\nConnection: keep-alive\r\n\r\n";

static double now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec + t.tv_nsec * 1e-9;
}

static void fail(const char *what) {
    fprintf(stderr, "load: %s\n", what);
    exit(1);
}

int main(int argc, char **argv) {
    if (argc != 5) fail("PORT CONNECTIONS REQUESTS DEPTH");
    int port = atoi(argv[1]), connections = atoi(argv[2]), requests = atoi(argv[3]), depth = atoi(argv[4]);
    size_t size = sizeof REQUEST - 1, answer = 0;
    char *out = malloc(size * depth), *in = malloc(1 << 20);
    for (int i = 0; i < depth; i++) memcpy(out + i * size, REQUEST, size);
    double start = now();
    for (int c = 0; c < connections; c++) {
        int fd = socket(AF_INET, SOCK_STREAM, 0), one = 1;
        struct sockaddr_in a = {.sin_family = AF_INET, .sin_port = htons(port), .sin_addr.s_addr = htonl(INADDR_LOOPBACK)};
        if (fd < 0 || connect(fd, (struct sockaddr *)&a, sizeof a)) fail("connect");
        setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof one);
        for (int sent = 0; sent < requests; sent += depth) {
            if (write(fd, out, size * depth) != (ssize_t)(size * depth)) fail("write");
            size_t have = 0, want = answer * depth;
            // The first answer says how long each is.
            while (have == 0 || have < want) {
                ssize_t n = read(fd, in + have, (1 << 20) - have);
                if (n <= 0) fail("read");
                have += n;
                if (answer == 0) {
                    char *body = memmem(in, have, "Hello, world\n", 13);
                    if (!body) continue;
                    answer = body - in + 13;
                    want = answer * depth;
                }
            }
            if (have != want) fail("an answer of another length");
            for (int i = 0; i < depth; i++) {
                if (memcmp(in + i * answer, "HTTP/1.1 200 OK\r\n", 17) || memcmp(in + (i + 1) * answer - 13, "Hello, world\n", 13)) fail("a wrong answer");
            }
        }
        close(fd);
    }
    printf("%.6f\n", now() - start);
    return 0;
}
