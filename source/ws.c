// Minimal WebSocket client (plain ws://) over BSD sockets.
// Works on the 3DS (libctru soc) and on Linux (for the PC test harness).
#include "ws.h"
#include <string.h>
#include <stdio.h>
#include <stdlib.h>
#include <errno.h>
#include <fcntl.h>
#include <unistd.h>
#include <poll.h>
#include <sys/socket.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <arpa/inet.h>

#define RBUF (1 << 20)
static int sock = -1;
static int st = WS_IDLE;
static unsigned char *rb;      // receive buffer
static int rlen;
static unsigned char *msg;     // reassembled fragmented message
static int mlen, mcap;
static char err[96];

const char *ws_error(void) { return err; }
int ws_state(void) { return st; }

static void fail(const char *m) {
    snprintf(err, sizeof err, "%s", m);
    if (sock >= 0) close(sock);
    sock = -1; st = WS_ERROR;
}

static void b64(const unsigned char *in, int n, char *out) {
    static const char t[] = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    int o = 0;
    for (int i = 0; i < n; i += 3) {
        unsigned v = in[i] << 16 | (i + 1 < n ? in[i + 1] << 8 : 0) | (i + 2 < n ? in[i + 2] : 0);
        out[o++] = t[v >> 18 & 63]; out[o++] = t[v >> 12 & 63];
        out[o++] = i + 1 < n ? t[v >> 6 & 63] : '=';
        out[o++] = i + 2 < n ? t[v & 63] : '=';
    }
    out[o] = 0;
}

static int sendall(const unsigned char *d, int n) {
    int sent = 0, spins = 0;
    while (sent < n) {
        int r = send(sock, d + sent, n - sent, 0);
        if (r > 0) { sent += r; continue; }
        if (r < 0 && (errno == EAGAIN || errno == EWOULDBLOCK) && spins++ < 2000) {
            struct pollfd p = { sock, POLLOUT, 0 }; poll(&p, 1, 5); continue;
        }
        return -1;
    }
    return 0;
}

int ws_open(const char *ip, int port, const char *path, const char *origin) {
    ws_close();
    if (!rb) rb = malloc(RBUF);
    rlen = 0; mlen = 0; err[0] = 0;
    sock = socket(AF_INET, SOCK_STREAM, IPPROTO_TCP);
    if (sock < 0) { fail("Couldn't create a network socket."); return -1; }
    struct sockaddr_in a; memset(&a, 0, sizeof a);
    a.sin_family = AF_INET; a.sin_port = htons(port);
    if (inet_pton(AF_INET, ip, &a.sin_addr) != 1) { fail("Bad server address."); return -1; }
    // blocking connect (the caller draws a "connecting" screen first)
    if (connect(sock, (struct sockaddr *)&a, sizeof a) < 0) { fail("Couldn't reach the game server."); return -1; }
    { int one = 1; setsockopt(sock, IPPROTO_TCP, TCP_NODELAY, &one, sizeof one); }
    fcntl(sock, F_SETFL, fcntl(sock, F_GETFL, 0) | O_NONBLOCK);

    unsigned char key[16]; for (int i = 0; i < 16; i++) key[i] = rand() & 255;
    char k64[32]; b64(key, 16, k64);
    char req[512];
    int n = snprintf(req, sizeof req,
        "GET %s HTTP/1.1\r\nHost: %s:%d\r\nUpgrade: websocket\r\nConnection: Upgrade\r\n"
        "Sec-WebSocket-Key: %s\r\nSec-WebSocket-Version: 13\r\nOrigin: %s\r\n\r\n",
        path, ip, port, k64, origin);
    if (sendall((unsigned char *)req, n) < 0) { fail("Lost connection while joining."); return -1; }
    st = WS_HANDSHAKE;
    return 0;
}

int ws_send(const void *data, int n) {
    if (st != WS_OPEN) return -1;
    unsigned char f[16 + 256]; unsigned char *buf = f;
    if (n > 256) buf = malloc(n + 16);
    int h = 0;
    buf[h++] = 0x82;                       // FIN + binary
    if (n < 126) buf[h++] = 0x80 | n;
    else { buf[h++] = 0x80 | 126; buf[h++] = n >> 8; buf[h++] = n & 255; }
    unsigned char mk[4]; for (int i = 0; i < 4; i++) mk[i] = rand() & 255;
    memcpy(buf + h, mk, 4); h += 4;
    const unsigned char *d = data;
    for (int i = 0; i < n; i++) buf[h + i] = d[i] ^ mk[i & 3];
    int r = sendall(buf, h + n);
    if (buf != f) free(buf);
    if (r < 0) fail("Lost connection to the server.");
    return r;
}

static void ctrl(int op, const unsigned char *p, int n) {
    if (op == 9) {                          // ping -> pong
        unsigned char f[8 + 125]; int h = 0;
        if (n > 125) n = 125;
        f[h++] = 0x8A; f[h++] = 0x80 | n;
        unsigned char mk[4] = { 1, 2, 3, 4 }; memcpy(f + h, mk, 4); h += 4;
        for (int i = 0; i < n; i++) f[h + i] = p[i] ^ mk[i & 3];
        sendall(f, h + n);
    } else if (op == 8) {
        if (sock >= 0) close(sock);
        sock = -1; st = WS_CLOSED;
        snprintf(err, sizeof err, "The server closed the connection.");
    }
}

int ws_poll(ws_cb cb, void *ud) {
    if (sock < 0) return -1;
    int got = 0;
    for (;;) {
        if (rlen >= RBUF) { fail("Server sent too much data."); return -1; }
        int r = recv(sock, rb + rlen, RBUF - rlen, 0);
        if (r > 0) { rlen += r; got = 1; continue; }
        if (r == 0) { if (sock >= 0) close(sock); sock = -1; st = WS_CLOSED; if (!err[0]) snprintf(err, sizeof err, "The server closed the connection."); break; }
        if (errno == EAGAIN || errno == EWOULDBLOCK) break;
        fail("Lost connection to the server."); return -1;
    }
    int pos = 0;
    if (st == WS_HANDSHAKE) {
        unsigned char *e = NULL;
        for (int i = 0; i + 3 < rlen; i++) if (!memcmp(rb + i, "\r\n\r\n", 4)) { e = rb + i; break; }
        if (!e) { if (st == WS_CLOSED) fail("The server refused the connection."); return 0; }
        if (rlen < 12 || memcmp(rb + 9, "101", 3)) { fail("The server refused the connection."); return -1; }
        pos = (int)(e - rb) + 4;
        st = WS_OPEN;
        if (cb) cb(NULL, 0, ud);           // "opened" notification
    }
    while (st == WS_OPEN || (st == WS_CLOSED && pos < rlen)) {
        if (rlen - pos < 2) break;
        unsigned char *p = rb + pos;
        int fin = p[0] & 0x80, op = p[0] & 15, masked = p[1] & 0x80;
        long long len = p[1] & 127; int h = 2;
        if (len == 126) { if (rlen - pos < 4) break; len = p[2] << 8 | p[3]; h = 4; }
        else if (len == 127) { if (rlen - pos < 10) break; len = 0; for (int i = 0; i < 8; i++) len = len << 8 | p[2 + i]; h = 10; }
        if (masked) h += 4;
        if (len > RBUF) { fail("Server sent a giant message."); return -1; }
        if (rlen - pos < h + len) break;
        unsigned char *pl = p + h;
        if (masked) for (long long i = 0; i < len; i++) pl[i] ^= p[h - 4 + (i & 3)];
        if (op >= 8) ctrl(op, pl, (int)len);
        else {
            if (op != 0) mlen = 0;
            if (fin && mlen == 0) { if (cb) cb(pl, (int)len, ud); }
            else {
                if (mlen + len > mcap) { mcap = (int)(mlen + len) * 2; msg = realloc(msg, mcap); }
                memcpy(msg + mlen, pl, len); mlen += (int)len;
                if (fin) { if (cb) cb(msg, mlen, ud); mlen = 0; }
            }
        }
        pos += h + (int)len;
    }
    if (pos > 0) { memmove(rb, rb + pos, rlen - pos); rlen -= pos; }
    return got;
}

void ws_close(void) {
    if (sock >= 0) {
        if (st == WS_OPEN) { unsigned char f[6] = { 0x88, 0x80, 0, 0, 0, 0 }; send(sock, f, 6, 0); }
        close(sock);
    }
    sock = -1; st = WS_IDLE;
}

/* --- quick latency probe: start TCP connects to several servers at once,
   return the index of the first one that answers (or -1) --- */
int ws_fastest(const char **ips, const int *ports, int n, int timeout_ms) {
    if (n > 16) n = 16;
    int fd[16]; struct pollfd pf[16]; int live = 0;
    for (int i = 0; i < n; i++) {
        fd[i] = socket(AF_INET, SOCK_STREAM, IPPROTO_TCP);
        pf[i].fd = -1; pf[i].events = POLLOUT; pf[i].revents = 0;
        if (fd[i] < 0) continue;
        fcntl(fd[i], F_SETFL, fcntl(fd[i], F_GETFL, 0) | O_NONBLOCK);
        struct sockaddr_in a; memset(&a, 0, sizeof a);
        a.sin_family = AF_INET; a.sin_port = htons(ports[i]);
        if (inet_pton(AF_INET, ips[i], &a.sin_addr) != 1) { close(fd[i]); fd[i] = -1; continue; }
        int r = connect(fd[i], (struct sockaddr *)&a, sizeof a);
        if (r == 0) { for (int j = 0; j <= i; j++) if (fd[j] >= 0) close(fd[j]); return i; }
        if (errno != EINPROGRESS && errno != EWOULDBLOCK && errno != EAGAIN) { close(fd[i]); fd[i] = -1; continue; }
        pf[i].fd = fd[i]; live++;
    }
    int best = -1, waited = 0;
    while (live > 0 && best < 0 && waited < timeout_ms) {
        int r = poll(pf, n, 50); waited += 50;
        if (r <= 0) continue;
        for (int i = 0; i < n; i++) {
            if (pf[i].fd < 0 || !pf[i].revents) continue;
            if ((pf[i].revents & POLLOUT) && !(pf[i].revents & (POLLERR | POLLHUP))) { best = i; break; }
            pf[i].fd = -1; live--;
        }
    }
    for (int i = 0; i < n; i++) if (fd[i] >= 0) close(fd[i]);
    return best;
}

/* --- ping several servers at once: ms[i] = TCP connect time in ms, or -1 if no answer --- */
int ws_ping_many(const char **ips, const int *ports, int n, int timeout_ms, int *ms) {
    if (n > 32) n = 32;
    int fd[32]; struct pollfd pf[32]; int live = 0, got = 0;
    for (int i = 0; i < n; i++) {
        ms[i] = -1; pf[i].fd = -1; pf[i].events = POLLOUT; pf[i].revents = 0;
        fd[i] = socket(AF_INET, SOCK_STREAM, IPPROTO_TCP);
        if (fd[i] < 0) continue;
        fcntl(fd[i], F_SETFL, fcntl(fd[i], F_GETFL, 0) | O_NONBLOCK);
        struct sockaddr_in a; memset(&a, 0, sizeof a);
        a.sin_family = AF_INET; a.sin_port = htons(ports[i]);
        if (inet_pton(AF_INET, ips[i], &a.sin_addr) != 1) { close(fd[i]); fd[i] = -1; continue; }
        int r = connect(fd[i], (struct sockaddr *)&a, sizeof a);
        if (r == 0) { ms[i] = 1; got++; continue; }
        if (errno != EINPROGRESS && errno != EWOULDBLOCK && errno != EAGAIN) { close(fd[i]); fd[i] = -1; continue; }
        pf[i].fd = fd[i]; live++;
    }
    int waited = 0;
    while (live > 0 && waited < timeout_ms) {
        int r = poll(pf, n, 10); waited += 10;
        if (r <= 0) continue;
        for (int i = 0; i < n; i++) {
            if (pf[i].fd < 0 || !pf[i].revents) continue;
            if ((pf[i].revents & POLLOUT) && !(pf[i].revents & (POLLERR | POLLHUP))) { ms[i] = waited; got++; }
            pf[i].fd = -1; live--;
        }
    }
    for (int i = 0; i < n; i++) if (fd[i] >= 0) close(fd[i]);
    return got;
}
