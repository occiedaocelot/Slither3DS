#pragma once
enum { WS_IDLE = 0, WS_HANDSHAKE, WS_OPEN, WS_CLOSED, WS_ERROR };
// data==NULL,len==0 means "connection opened"
typedef void (*ws_cb)(const unsigned char *data, int len, void *ud);
int ws_open(const char *ip, int port, const char *path, const char *origin);
int ws_send(const void *data, int n);
int ws_poll(ws_cb cb, void *ud);
int ws_state(void);
void ws_close(void);
const char *ws_error(void);
int ws_fastest(const char **ips, const int *ports, int n, int timeout_ms);
int ws_ping_many(const char **ips, const int *ports, int n, int timeout_ms, int *ms);
