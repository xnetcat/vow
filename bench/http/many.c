// Many connections at once to a server on 127.0.0.1: `many PORT CONNECTIONS SECONDS [IDLE]`. Each of CONNECTIONS sends a request, waits for the answer,
// checks it, and sends the next one; IDLE more are open and send one request at the beginning and one at the end. One thread with epoll. It prints the
// requests per second, the times for an answer that half, 99 % and 99.9 % of them did not pass, the longest one, in microseconds, and how many
// connections got no answer.

#include <arpa/inet.h>
#include <errno.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/epoll.h>
#include <sys/resource.h>
#include <sys/socket.h>
#include <time.h>
#include <unistd.h>

static const char REQUEST[] =
    "GET /hello?name=benchmark HTTP/1.1\r\nHost: 127.0.0.1\r\nUser-Agent: load/1.0\r\nAccept: text/html,application/xhtml+xml\r\n"
    "Accept-Language: en\r\nAccept-Encoding: gzip, deflate\r\nCookie: session=0123456789abcdef; theme=dark\r\nConnection: keep-alive\r\n\r\n";

struct conn { int fd, have, idle; int64_t sent; uint64_t answers; char in[2048]; };

static int64_t now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec * 1000000000ll + t.tv_nsec;
}

static void fail(const char *what) {
    fprintf(stderr, "many: %s: %s\n", what, strerror(errno));
    exit(1);
}

static void ask(struct conn *c) {
    c->have = 0;
    c->sent = now();
    if (write(c->fd, REQUEST, sizeof REQUEST - 1) != (ssize_t)(sizeof REQUEST - 1)) fail("write");
}

static int up(const void *a, const void *b) {
    uint32_t x = *(const uint32_t *)a, y = *(const uint32_t *)b;
    return x < y ? -1 : x > y;
}

int main(int argc, char **argv) {
    if (argc < 4) fail("PORT CONNECTIONS SECONDS [IDLE]");
    int port = atoi(argv[1]), busy = atoi(argv[2]), idle = argc > 4 ? atoi(argv[4]) : 0, n = busy + idle, epoll = epoll_create1(0), open = 0;
    double seconds = atof(argv[3]);
    struct rlimit files = {n + 64, n + 64};
    setrlimit(RLIMIT_NOFILE, &files);
    struct conn *all = calloc(n, sizeof *all);
    size_t count = 0, room = 1 << 22;
    uint32_t *times = malloc(room * sizeof *times);
    for (int i = 0; i < n; i++) {
        struct conn *c = &all[i];
        struct sockaddr_in a = {.sin_family = AF_INET, .sin_port = htons(port), .sin_addr.s_addr = htonl(INADDR_LOOPBACK)};
        int one = 1;
        c->fd = socket(AF_INET, SOCK_STREAM, 0);
        if (c->fd < 0 || connect(c->fd, (struct sockaddr *)&a, sizeof a)) fail("connect");
        setsockopt(c->fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof one);
        struct epoll_event e = {.events = EPOLLIN, .data.ptr = c};
        if (epoll_ctl(epoll, EPOLL_CTL_ADD, c->fd, &e)) fail("epoll");
        c->idle = i >= busy;
        open++;
    }
    int64_t start = now(), end = start + (int64_t)(seconds * 1e9);
    // The idle ones first, so that whoever keeps a thread for each has none for the others.
    for (int i = n - 1; i >= 0; i--) ask(&all[i]);
    while (now() < end) {
        struct epoll_event e[256];
        int k = epoll_wait(epoll, e, 256, 100);
        for (int j = 0; j < k; j++) {
            struct conn *c = e[j].data.ptr;
            ssize_t r = read(c->fd, c->in + c->have, sizeof c->in - 1 - c->have);
            if (r <= 0) {
                if (!c->idle) fail(r ? "read" : "the server closed a connection");
                epoll_ctl(epoll, EPOLL_CTL_DEL, c->fd, NULL);
                continue;
            }
            c->have += r;
            c->in[c->have] = 0;
            char *body = strstr(c->in, "\r\n\r\n");
            if (!body || strlen(body + 4) < 13) continue;
            if (memcmp(c->in, "HTTP/1.1 200 OK\r\n", 17) || strcmp(body + 4, "Hello, world\n")) fail("a wrong answer");
            c->answers++;
            if (c->idle) continue;
            if (count == room) times = realloc(times, (room *= 2) * sizeof *times);
            times[count++] = (now() - c->sent) / 1000;
            ask(c);
        }
    }
    double took = (now() - start) / 1e9;
    int silent = 0;
    for (int i = 0; i < n; i++) silent += all[i].answers == 0;
    if (count == 0) fail("no answers");
    qsort(times, count, sizeof *times, up);
    printf("%.0f %u %u %u %u %d\n", count / took, times[count / 2], times[count * 99 / 100], times[count * 999 / 1000], times[count - 1], silent);
    return 0;
}
