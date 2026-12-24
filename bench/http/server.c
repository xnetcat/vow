// server.vow in C: one thread, one connection at a time, and the same work for each
// request. The first line and every field are checked byte by byte and kept as strings of
// their own; lengths, transfer codings and `Connection` are obeyed; the answer has a date.
// It also has the same limits and time limits, and reads and writes with the same calls.
// Chunked bodies, which this benchmark does not send, are refused.

#define _GNU_SOURCE
#include <arpa/inet.h>
#include <errno.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <signal.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <strings.h>
#include <sys/socket.h>
#include <sys/time.h>
#include <time.h>
#include <unistd.h>

#ifndef SOCK_CLOEXEC  // macOS
#define SOCK_CLOEXEC 0
#define accept4(l, address, length, flags) accept(l, address, length)
#endif

enum { BUFFER = 65536, MAX_LINE = 8192, MAX_HEADERS = 65536, MAX_FIELDS = 100, MAX_BODY = 1 << 20 };

typedef struct {
    int fd;
    size_t at, end;
    time_t until;
    char buffer[BUFFER];
} Conn;

typedef struct {
    char *name, *value;
} Field;

static bool token_byte(unsigned char c) {
    return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || (c != 0 && strchr("!#$%&'*+-.^_`|~", c));
}

static void *must(void *p) {
    if (!p) abort();
    return p;
}

static time_t now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec;
}

// Reads more; 0, or the status to answer, or -1.
static int more(Conn *c) {
    time_t t = now();
    if (c->until == 0) c->until = t + 60;
    if (t >= c->until) return 408;
    ssize_t n;
    do n = read(c->fd, c->buffer, BUFFER);
    while (n < 0 && errno == EINTR);
    if (n < 0) return errno == EAGAIN ? 408 : -1;
    if (n == 0) return 400;
    c->at = 0;
    c->end = n;
    return 0;
}

// The next line without CR LF as a string, or a status.
static int line(Conn *c, size_t most, int too_long, char **out, size_t *len) {
    size_t used = 0, room = 0;
    char *s = NULL;
    for (;;) {
        char *from = c->buffer + c->at;
        size_t have = c->end - c->at;
        char *stop = memchr(from, '\n', have);
        size_t n = stop ? (size_t)(stop - from) : have;
        if (used + n > most + 1) {
            free(s);
            return too_long;
        }
        if (used + n + 1 > room) s = must(realloc(s, room = (used + n + 1) * 2));
        memcpy(s + used, from, n);
        used += n;
        c->at += n + (stop != NULL);
        if (stop) break;
        int status = more(c);
        if (status) {
            free(s);
            return status;
        }
    }
    if (used == 0 || s[used - 1] != '\r') {
        free(s);
        return 400;
    }
    s[used - 1] = 0;
    *out = s;
    *len = used - 1;
    return 0;
}

static bool send_all(int fd, const char *s, size_t n) {
    while (n > 0) {
        ssize_t w = write(fd, s, n);
        if (w < 0 && errno == EINTR) continue;
        if (w <= 0) return false;
        s += w;
        n -= w;
    }
    return true;
}

static bool answer(Conn *c, int status, const char *reason, const char *body, bool closes, bool bare) {
    char head[512], date[64];
    time_t t = time(NULL);
    struct tm tm;
    gmtime_r(&t, &tm);
    strftime(date, sizeof date, "%a, %d %b %Y %H:%M:%S GMT", &tm);
    int n = snprintf(head, sizeof head,
                     "HTTP/1.1 %d %s\r\ndate: %s\r\ncontent-type: text/plain; charset=utf-8\r\ncontent-length: %zu\r\n%s\r\n%s", status, reason,
                     date, strlen(body), closes ? "connection: close\r\n" : "", bare ? "" : body);
    return send_all(c->fd, head, n);
}

static bool lists(const char *value, const char *what) {
    size_t n = strlen(what);
    while (*value) {
        value += strspn(value, " \t,");
        size_t len = strcspn(value, ",");
        size_t end = len;
        while (end > 0 && (value[end - 1] == ' ' || value[end - 1] == '\t')) end--;
        if (end == n && strncasecmp(value, what, n) == 0) return true;
        value += len;
    }
    return false;
}

static int read_request(Conn *c, bool *closes, bool *bare) {
    char *first, *body = NULL;
    size_t len;
    int count = 0, status = line(c, MAX_LINE, 414, &first, &len);
    if (status) return status;
    Field fields[MAX_FIELDS];
    char *method = NULL, *target = NULL;
    status = 400;

    char *a = strchr(first, ' '), *b = a ? strchr(a + 1, ' ') : NULL;
    if (!b || strlen(first) != len || strncmp(b + 1, "HTTP/1.", 7) != 0 || strlen(b + 1) != 8 || b[8] < '0' || b[8] > '9') goto done;
    int minor = b[8] != '0';
    if (a == first || a[1] != '/') goto done;
    for (char *p = first; p < a; p++)
        if (!token_byte(*p)) goto done;
    for (char *p = a + 1; p < b; p++)
        if (*p < 33 || *p > 126) goto done;
    method = must(strndup(first, a - first));
    target = must(strndup(a + 1, b - a - 1));
    *bare = strcmp(method, "HEAD") == 0;

    size_t room = MAX_HEADERS;
    for (;;) {
        char *l;
        int s = line(c, room, 431, &l, &len);
        if (s) {
            status = s;
            goto done;
        }
        if (len == 0) {
            free(l);
            break;
        }
        char *colon = strchr(l, ':');
        bool good = colon && colon != l && count < MAX_FIELDS;
        for (char *p = l; good && p < colon; p++) good = token_byte(*p);
        for (char *p = colon + 1; good && p < l + len; p++) good = (unsigned char)*p >= 32 ? *p != 127 : *p == '\t';
        if (!good || room < len + 2) {
            free(l);
            goto done;
        }
        room -= len + 2;
        char *from = colon + 1, *to = l + len;
        while (*from == ' ' || *from == '\t') from++;
        while (to > from && (to[-1] == ' ' || to[-1] == '\t')) to--;
        fields[count].name = must(strndup(l, colon - l));
        fields[count++].value = must(strndup(from, to - from));
        free(l);
    }

    int hosts = 0;
    long long length = -1;
    bool close_ = false, keep = false;
    for (int i = 0; i < count; i++) {
        const char *name = fields[i].name, *value = fields[i].value;
        if (strcasecmp(name, "host") == 0) {
            hosts++;
            for (const char *p = value; *p; p++)
                if (!token_byte(*p) && !strchr(":[]", *p)) goto done;
        } else if (strcasecmp(name, "content-length") == 0) {
            size_t n = strlen(value);
            if (length >= 0 || n < 1 || n > 18 || strspn(value, "0123456789") != n) goto done;
            length = atoll(value);
        } else if (strcasecmp(name, "transfer-encoding") == 0 || strcasecmp(name, "expect") == 0) {
            goto done;
        } else if (strcasecmp(name, "connection") == 0) {
            close_ |= lists(value, "close");
            keep |= lists(value, "keep-alive");
        }
    }
    if (hosts > 1 || (hosts == 0 && minor)) goto done;
    *closes = close_ || (minor == 0 && !keep);
    if (length > MAX_BODY) {
        status = 413;
        goto done;
    }
    if (length > 0) {
        body = must(malloc(length));
        for (long long have = 0; have < length;) {
            size_t n = c->end - c->at;
            if (n == 0) {
                int s = more(c);
                if (s) {
                    status = s;
                    goto done;
                }
                continue;
            }
            if ((long long)n > length - have) n = length - have;
            memcpy(body + have, c->buffer + c->at, n);
            c->at += n;
            have += n;
        }
    }
    status = 0;
done:
    for (int i = 0; i < count; i++) {
        free(fields[i].name);
        free(fields[i].value);
    }
    free(first);
    free(method);
    free(target);
    free(body);
    return status;
}

static void serve(int fd) {
    int one = 1;
    struct timeval wait = {10, 0};
    setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof one);
    setsockopt(fd, SOL_SOCKET, SO_RCVTIMEO, &wait, sizeof wait);
    setsockopt(fd, SOL_SOCKET, SO_SNDTIMEO, &wait, sizeof wait);
    Conn *c = must(malloc(sizeof *c));
    c->fd = fd;
    c->at = c->end = 0;
    for (bool closes = false; !closes;) {
        if (c->at == c->end) {
            ssize_t n = read(fd, c->buffer, BUFFER);
            if (n <= 0) break;
            c->at = 0;
            c->end = n;
        }
        c->until = 0;
        bool bare = false;
        int status = read_request(c, &closes, &bare);
        if (status) {
            if (status > 0) answer(c, status, "Refused", "", true, false);
            break;
        }
        if (!answer(c, 200, "OK", "Hello, world\n", closes, bare)) break;
    }
    free(c);
    close(fd);
}

int main(int argc, char **argv) {
    int count = argc > 1 ? atoi(argv[1]) : 1, one = 1;
    signal(SIGPIPE, SIG_IGN);
    int l = socket(AF_INET, SOCK_STREAM | SOCK_CLOEXEC, 0);
    struct sockaddr_in a = {.sin_family = AF_INET, .sin_addr.s_addr = htonl(INADDR_LOOPBACK)};
    socklen_t len = sizeof a;
    setsockopt(l, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one);
    if (l < 0 || bind(l, (struct sockaddr *)&a, len) || listen(l, 1024) || getsockname(l, (struct sockaddr *)&a, &len)) return 1;
    printf("%d\n", ntohs(a.sin_port));
    fflush(stdout);
    while (count-- > 0) {
        int fd = accept4(l, NULL, NULL, SOCK_CLOEXEC);
        if (fd < 0) return 1;
        serve(fd);
    }
    return 0;
}
