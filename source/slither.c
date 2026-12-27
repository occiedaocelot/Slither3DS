// Slither3DS - a slither.io client for the Nintendo 3DS.
// Network protocol (version 19), login challenge and skin tables are ported
// from vlither by for-loop9 (https://github.com/for-loop9/vlither, GPL-3.0).
// This file is GPL-3.0 as well.
#include "game.h"
#include "ws.h"
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "font.h"
#include "skins.h"
#include "art.h"

#define PX(fb, x, y) (fb)[(x) * 240 + 239 - (y)]
#define RGB(r, g, b) (uint16_t)((((r) >> 3) << 11) | (((g) >> 2) << 5) | ((b) >> 3))
#define PI2 6.2831853f
#define PIf 3.1415926f
#define K64A (PI2 / 65536.0f)
#define CLIENT_VERSION 291
#define PROTOCOL_VERSION 19
#define VERSION_STR "v2.1"

static inline int clampi(int v, int a, int b) { return v < a ? a : v > b ? b : v; }
static inline uint16_t mix565(uint16_t a, uint16_t b, int t) {
    int r = ((a >> 11) * (256 - t) + (b >> 11) * t) >> 8;
    int g = (((a >> 5) & 63) * (256 - t) + ((b >> 5) & 63) * t) >> 8;
    int bb = ((a & 31) * (256 - t) + (b & 31) * t) >> 8;
    return (uint16_t)((r << 11) | (g << 5) | bb);
}
static inline uint16_t add565(uint16_t a, uint16_t b, int t) {   // additive glow
    int r = (a >> 11) + (((b >> 11) * t) >> 8); if (r > 31) r = 31;
    int g = ((a >> 5) & 63) + ((((b >> 5) & 63) * t) >> 8); if (g > 63) g = 63;
    int bb = (a & 31) + (((b & 31) * t) >> 8); if (bb > 31) bb = 31;
    return (uint16_t)((r << 11) | (g << 5) | bb);
}
static float angdiff(float a) { if (a > PIf || a < -PIf) { a = fmodf(a, PI2); if (a > PIf) a -= PI2; else if (a < -PIf) a += PI2; } return a; }
static float wrapang(float a) { a = fmodf(a, PI2); if (a < 0) a += PI2; return a; }

/* ================================================================ settings */
typedef struct { char magic[4]; char nick[25]; uint8_t skin; uint8_t zoom; uint8_t nomusic;
                 uint8_t srvMode; uint8_t aiDiff; int16_t srvClu; char custom[24]; uint16_t customSid; uint16_t pad3; } Save;   // srvMode: 0 auto, 1 group, 2 custom
#define SAVE_V1 32   /* size of saves from v1.0-v1.3 */
static Save sv;
static int sv_dirty;

/* ================================================================ world */
typedef struct { float x, y, iang, fx, fy; } BP;   // fx/fy: display offset that eases to 0
typedef struct {
    int id;
    float x, y, ang, wang, eang, ehang, sp, fam;
    int dir, sct;
    float sc, scang, spang, ssp, fsp, msl;
    int cv; char nk[25];
    uint8_t pat[64]; int patn;    // color stripes
    BP *pts; int np, cap;
    int tailOff; uint8_t growing;   // body points dropped so far (keeps stripes in place), last update grew
    BP ghost[8]; int hasGhost; float tr, hfx, hfy;   // recently dropped tail points (newest first), smoothed tail slide, head offset
    int dead; float dead_amt, alive_amt;
} Snake;
typedef struct { int id; float x, y, sz; uint8_t cv; uint8_t eaten; int16_t ebid; float eat, grow, wob; } Food;
typedef struct { int id; float x, y, sz, ang, wang, sp; int dir; uint8_t cv; uint8_t eaten; int ebid; float eat; } Prey;

#define MAXSN 300
#define MAXFOOD 6000
#define MAXPREY 200
static Snake sn[MAXSN]; static int nsn;
static Food fd[MAXFOOD]; static int nfd;
static Prey pr[MAXPREY]; static int npr;

static int grd = 21600, sector_size = 480, mscps = 411;
static float ssd256 = 1.875f, spangdv = 4.8f, nsp1 = 5.39f, nsp2 = 0.4f, nsp3 = 14, mamu = 0.033f, mamu2 = 0.028f, cst = 0.43f;
static int protocol_version, default_msl = 42, real_sid;
static float flux_grd = 21000, real_flux_grd = 21000;
static float fmlts[4096], fpsls[4096];
static int my_id = -1;
static int lfsx, lfsy, lfcv, lfvsx, lfvsy, lfesid;
static float view_x, view_y;
static int kills, rank, slither_count;
typedef struct { char nk[25]; int score; int cv; } LB;
static LB lb[10]; static int nlb, lb_pos;
#define MMS 512
static uint8_t mm[MMS * MMS]; static int mmsz = 80, mm_have;   // server minimap (up to 512x512)
static float ping_ms = 0; static int wfpr; static double last_ping_mtm, ctm;
static float lag_mult = 1; static int lagging;
static double last_e_mtm, last_accel_mtm; static int lsang = -1, md;
static int final_len, best_len, last_len, stayed;

/* ================================================================ app state */
enum { ST_TITLE, ST_FIND, ST_CONNECT, ST_JOIN, ST_PLAY, ST_DEAD, ST_ERR, ST_SRVLOAD, ST_SERVERS };
static int state = ST_TITLE;
static float stime;               // ms in current state
static char errmsg[160];
static char server_ip[64]; static int server_port;
static float want_ang = 0; static int boosting;
static float user_zoom = 1.0f;
static float gsc_cur = 0.5f;
static int touch_was;
static int skin_prev_anim;

typedef struct { char ip[16]; int port, ac, clu, active, sid; } Srv;
static Srv srv[512]; static int nsrv;
static int last_cluster = -1;
typedef struct { int clu, ping, players, servers, port0; char ip[16]; } Group;
static Group grp[32]; static int ngrp, srvsel, srvtop, srv_list_ok;

static void set_state(int s) { state = s; stime = 0; }

/* ================================================================ snakes */
static Snake *get_snake(int id) { for (int i = 0; i < nsn; i++) if (sn[i].id == id) return &sn[i]; return NULL; }
static Snake *me(void) { return my_id >= 0 ? get_snake(my_id) : NULL; }
static void sn_free(Snake *o) { free(o->pts); o->pts = NULL; o->np = o->cap = 0; }
static void sn_remove(int i) { sn_free(&sn[i]); sn[i] = sn[--nsn]; }
static void pts_push(Snake *o, BP p) {
    if (o->np >= o->cap) { o->cap = o->cap ? o->cap * 2 : 64; o->pts = realloc(o->pts, o->cap * sizeof(BP)); }
    o->pts[o->np++] = p;
}
static void pts_pop_front(Snake *o) { if (o->np > 0) { memmove(o->pts, o->pts + 1, (o->np - 1) * sizeof(BP)); o->np--; } }
static void tail_drop(Snake *o) {   // remove the oldest point but keep drawing it until the tail slides past
    if (o->np <= 1) return;
    memmove(o->ghost + 1, o->ghost, 7 * sizeof(BP)); o->ghost[0] = o->pts[0];
    if (o->hasGhost < 8) o->hasGhost++;
    pts_pop_front(o); o->tailOff++;
    o->tr -= 1; if (o->tr < -o->hasGhost) o->tr = (float)-o->hasGhost;
}
static void sn_resize(Snake *o) {
    o->sc = fminf(6, 1 + (o->sct - 2) / 106.0f);
    o->scang = .13f + .87f * powf((7 - o->sc) / 6.0f, 2);
    o->ssp = nsp1 + nsp2 * o->sc; o->fsp = o->ssp + .1f;
}
static void sn_set_skin(Snake *o, int cv) {
    if (cv < 0 || cv >= NSKIN) cv = 0;
    o->cv = cv; o->patn = SKINS[cv][0];
    for (int i = 0; i < o->patn && i < 64; i++) o->pat[i] = SKINS[cv][1 + i] % NCOL;
    if (o->patn < 1) { o->patn = 1; o->pat[0] = 0; }
}
static int score_of(int sct, float fam) {
    if (sct < 0) sct = 0;
    if (sct > 4095) sct = 4095;
    return (int)floorf((fpsls[sct] + fam / fmlts[sct] - 1) * 15 - 5);
}
static void set_mscps(int n) {
    if (n < 1) n = 1;
    if (n > 2000) n = 2000;
    mscps = n;
    for (int i = 0; i < 4096; i++) {
        if (i <= mscps) {
            fmlts[i] = i >= mscps ? fmlts[i - 1] : powf(1 - i / (float)mscps, 2.25f);
            fpsls[i] = i == 0 ? 0 : fpsls[i - 1] + 1 / fmlts[i - 1];
        } else { fmlts[i] = fmlts[mscps]; fpsls[i] = fpsls[mscps]; }
    }
}
static void reset_world(void) {
    real_sid = 0;
    for (int i = 0; i < nsn; i++) sn_free(&sn[i]);
    nsn = nfd = npr = 0; my_id = -1; nlb = 0; mm_have = 0; kills = 0; rank = slither_count = 0;
    wfpr = 0; lag_mult = 1; lagging = 0; lsang = -1; md = 0; ping_ms = 0;
    memset(mm, 0, sizeof mm);
}

/* ================================================================ protocol */
static void decode_secret(const uint8_t *packet, int packet_len, uint8_t *result) {
    uint8_t string[92] = {0}; int si = 0;
    int a, b, c = 23, d = 0, e = 0, f = 1;
    while (f < 184 && f < packet_len) {
        b = packet[f]; f++;
        if (b <= 96) b += 32;
        b = (b - 97 - c) % 26; if (b < 0) b += 26;
        d *= 16; d += b; c += 17;
        if (e == 1) { if (si < 92) string[si++] = d; e = 0; d = 0; } else e++;
    }
    uint8_t s1[27] = {0}; int idx = 0;
    for (int i = 0; i < 92; i++) if ((i >= 9 && i <= 13) || (i >= 20 && i <= 41)) s1[idx++] = string[i];
    int b2 = 0;
    for (int i = 0; i < 27; i++) {
        int d2 = 65; a = s1[i];
        if (a >= 97) { d2 += 32; a -= 32; }
        a -= 65;
        if (i == 0) b2 = 3 + a;
        int e2 = (a + b2) % 26; b2 += 2 + a;
        result[i] = e2 + d2;
    }
}
static void send_login(void) {
    uint8_t ba[64]; int nl = (int)strlen(sv.nick); if (nl > 24) nl = 24;
    static const uint8_t cwa[20] = {54, 206, 204, 169, 97, 178, 74, 136, 124, 117, 14, 210, 106, 236, 8, 208, 136, 213, 140, 111};
    int m = 0;
    ba[m++] = 115; ba[m++] = 30; ba[m++] = CLIENT_VERSION >> 8 & 255; ba[m++] = CLIENT_VERSION & 255;
    memcpy(ba + m, cwa, 20); m += 20;
    ba[m++] = sv.skin; ba[m++] = nl;
    memcpy(ba + m, sv.nick, nl); m += nl;
    ba[m++] = 0; ba[m++] = 255;   // no accessory
    ws_send(ba, m);
}

#define U8 (a[m])
#define U16 (a[m] << 8 | a[m + 1])
#define U24 (a[m] << 16 | a[m + 1] << 8 | a[m + 2])

static void add_food(int sx, int sy, int rx, int ry, int cv, float rad, int fast) {
    if (nfd >= MAXFOOD) return;
    Food *f = &fd[nfd++];
    f->id = sx << 24 | sy << 16 | rx << 8 | ry;
    f->x = sx * sector_size + rx * ssd256; f->y = sy * sector_size + ry * ssd256;
    f->sz = rad; f->cv = cv % NCOL; f->eaten = 0; f->ebid = -1; f->eat = 0;
    f->grow = fast ? 0.f : 0.f; f->wob = (rand() & 1023) / 1023.f * PI2;
}

static int offline;   // playing against A.I. (ai.h) instead of a real server
static void ai_input(const uint8_t *b, int n);
static int net_send(const void *d, int n) { if (offline) { ai_input(d, n); return n; } return ws_send(d, n); }

static void got_packet(const uint8_t *a, int alen) {
    char cmd = (char)a[0];
    int dlen = alen - 1, plen = alen, m = 1;
    if (cmd == '6') {
        uint8_t secret[27]; decode_secret(a, alen, secret);
        ws_send(secret, 27);
        send_login();
    } else if (cmd == 'a') {
        if (dlen < 20) return;
        grd = U24; m += 3;
        int nm = U16; m += 2;
        sector_size = U16; ssd256 = sector_size / 256.0f; m += 2;
        m += 2;
        spangdv = a[m] / 10.0f; m++;
        nsp1 = U16 / 100.0f; m += 2; nsp2 = U16 / 100.0f; m += 2; nsp3 = U16 / 100.0f; m += 2;
        mamu = U16 / 1e3f; m += 2; mamu2 = U16 / 1e3f; m += 2; cst = U16 / 1e3f; m += 2;
        protocol_version = 0;
        if (m < alen) protocol_version = a[m++];
        if (m < alen) default_msl = a[m++];
        if (m + 1 < alen) { real_sid = U16; m += 2; } else real_sid = 0;
        if (m + 2 < alen) { flux_grd = U24; m += 3; } else flux_grd = grd * .98f;
        real_flux_grd = flux_grd;
        set_mscps(nm);
        if (protocol_version != PROTOCOL_VERSION) {
            snprintf(errmsg, sizeof errmsg, "slither.io was updated (protocol %d, this app speaks %d). Check for a Slither3DS update!", protocol_version, PROTOCOL_VERSION);
            ws_close(); set_state(ST_ERR);
        }
    } else if (cmd == 's') {
        if (dlen < 3) return;
        int id = U16; m += 2;
        if (dlen > 6) {
            if (nsn >= MAXSN) return;
            Snake o; memset(&o, 0, sizeof o);
            o.ang = U24 * PI2 / 16777215.0f; m += 3;
            m++;    // dir
            o.wang = U24 * PI2 / 16777215.0f; m += 3;
            o.sp = U16 / 1e3f; m += 2;
            o.fam = U24 / 16777215.0f; m += 3;
            int cv = a[m++];
            o.x = U24 / 5.0f; m += 3; o.y = U24 / 5.0f; m += 3;
            int nl = a[m++];
            int cp = nl < 24 ? nl : 24; memcpy(o.nk, a + m, cp); o.nk[cp] = 0;
            for (int i = 0; i < cp; i++) if ((unsigned char)o.nk[i] < 32 || (unsigned char)o.nk[i] > 126) o.nk[i] = '?';
            m += nl;
            int skl = a[m++];
            sn_set_skin(&o, cv % NSKIN);
            if (skl > 0) {
                int pn = 0;
                for (int j = 8; j + 1 < skl && m + j + 1 < alen; j += 2)
                    for (int i = 0; i < a[m + j] && pn < 64; i++) pn++, o.pat[pn - 1] = a[m + j + 1] % NCOL;
                if (pn) o.patn = pn;
            }
            m += skl;
            m++;    // accessory
            float xx = 0, yy = 0; int fp = 0;
            while (m < alen) {
                BP p; p.iang = 0;
                if (!fp) { if (m + 6 > alen) break; xx = U24 / 5.0f; m += 3; yy = U24 / 5.0f; m += 3; fp = 1; }
                else if (m == alen - 2) { float ia = U16; p.iang = ia; m += 2; xx += cosf(ia * K64A) * default_msl; yy += sinf(ia * K64A) * default_msl; }
                else { xx += (a[m] - 127) / 2.0f; m++; yy += (a[m] - 127) / 2.0f; m++; }
                p.x = xx; p.y = yy; p.fx = p.fy = 0; pts_push(&o, p);
            }
            o.id = id; o.sct = o.np; o.msl = default_msl;
            o.eang = o.ehang = o.ang; o.dir = 0;
            o.spang = o.sp / spangdv; if (o.spang > 1) o.spang = 1;
            sn_resize(&o);
            o.alive_amt = 0;
            if (my_id < 0 && (state == ST_JOIN || state == ST_PLAY)) {
                my_id = id; view_x = xx; view_y = yy;
                o.alive_amt = 1;
                set_state(ST_PLAY);
            }
            sn[nsn++] = o;
        } else {
            int is_kill = a[m] == 1;
            for (int i = nsn - 1; i >= 0; i--) if (sn[i].id == id) {
                if (id == my_id) { /* keep my_id until 'v' */ }
                if (is_kill && !sn[i].dead) { sn[i].dead = 1; sn[i].dead_amt = 0; sn[i].id = -1234; }
                else sn_remove(i);
                break;
            }
        }
    } else if (cmd == 'e' || cmd == 'E' || cmd == '3' || cmd == '4' || cmd == '5' || cmd == 'd' || cmd == '7') {
        Snake *o;
        if (cmd == 'd' || cmd == '7' || (dlen <= 2 && (cmd == 'e' || cmd == 'E' || cmd == '3' || cmd == '4' || cmd == '5'))) o = me();
        else { int id = U16; m += 2; o = get_snake(id); }
        if (!o) return;
        int dir = -1; float ang = -1, wang = -1, speed = -1;
        if (plen == 6) { dir = cmd == 'e' ? 1 : 2; ang = a[m] * PI2 / 256; m++; wang = a[m] * PI2 / 256; m++; speed = a[m] / 18.0f; m++; }
        else if (plen == 5 || plen == 3) {
            if (cmd == 'e') { ang = a[m] * PI2 / 256; m++; speed = a[m] / 18.0f; m++; }
            else if (cmd == 'E') { dir = 1; wang = a[m] * PI2 / 256; m++; speed = a[m] / 18.0f; m++; }
            else if (cmd == '4') { dir = 2; wang = a[m] * PI2 / 256; m++; speed = a[m] / 18.0f; m++; }
            else if (cmd == '3') { dir = 1; ang = a[m] * PI2 / 256; m++; wang = a[m] * PI2 / 256; m++; }
            else if (cmd == '5') { dir = 2; ang = a[m] * PI2 / 256; m++; wang = a[m] * PI2 / 256; m++; }
        } else if (plen == 4 || plen == 2) {
            if (cmd == 'e') { ang = a[m] * PI2 / 256; m++; }
            else if (cmd == 'E') { dir = 1; wang = a[m] * PI2 / 256; m++; }
            else if (cmd == '4') { dir = 2; wang = a[m] * PI2 / 256; m++; }
            else if (cmd == '3') { speed = a[m] / 18.0f; m++; }
            else if (cmd == 'd') { dir = 1; ang = a[m] * PI2 / 256; m++; wang = a[m] * PI2 / 256; m++; speed = a[m] / 18.0f; m++; }
            else if (cmd == '7') { dir = 2; ang = a[m] * PI2 / 256; m++; wang = a[m] * PI2 / 256; m++; speed = a[m] / 18.0f; m++; }
        }
        if (dir != -1) o->dir = dir;
        if (ang != -1) o->ang = ang;
        if (wang != -1) { o->wang = wang; if (o->id != my_id) o->eang = wang; }
        if (speed != -1) { o->sp = speed; o->spang = o->sp / spangdv; if (o->spang > 1) o->spang = 1; }
    } else if (cmd == 'h') {
        int id = U16; m += 2;
        Snake *o = get_snake(id); if (o) o->fam = U24 / 16777215.0f;
    } else if (cmd == 'r') {
        int id = U16; m += 2;
        Snake *o = get_snake(id);
        if (o) {
            if (dlen >= 4) { o->fam = U24 / 16777215.0f; m += 3; }
            tail_drop(o);
            o->sct--; sn_resize(o);
        }
    } else if (cmd == 'R') {
        // rsc for my snake: unused
    } else if (cmd == 'g' || cmd == 'n' || cmd == 'G' || cmd == 'N' || cmd == '+' || cmd == '=') {
        int adding = cmd == 'n' || cmd == 'N' || cmd == '+';
        Snake *o;
        if (cmd == 'G' || cmd == 'N' || (cmd == '=' && dlen == 6) || (cmd == '+' && dlen == 9)) o = me();
        else { int id = U16; m += 2; o = get_snake(id); }
        if (!o || o->np < 1) return;
        if (adding) o->sct++;
        else tail_drop(o);
        o->growing = adding;
        BP *lp = &o->pts[o->np - 1];
        BP p; float xx, yy;
        if (cmd == '+' || cmd == '=') { p.iang = U16; m += 2; xx = U16; m += 2; yy = U16; m += 2; }
        else {
            float iang;
            if ((cmd == 'G' && dlen == 2) || (cmd == 'N' && dlen == 5) || (cmd == 'g' && dlen == 4) || (cmd == 'n' && dlen == 7)) { iang = U16; m += 2; }
            else iang = lp->iang;
            p.iang = iang;
            xx = lp->x + cosf(iang * K64A) * o->msl;
            yy = lp->y + sinf(iang * K64A) * o->msl;
        }
        if (adding) { o->fam = U24 / 16777215.0f; m += 3; }
        p.x = xx; p.y = yy; p.fx = p.fy = 0; pts_push(o, p);
        // body tightening (same as the official client)
        int k = o->np - 3;
        if (k >= 1) {
            int lm = k, n = 0; float mv = 0;
            for (int j = k - 1; j >= 0; j--) {
                n++; if (n <= 4) mv = cst * n / 4.0f;
                float ddx = (o->pts[lm].x - o->pts[j].x) * mv, ddy = (o->pts[lm].y - o->pts[j].y) * mv;
                o->pts[j].x += ddx; o->pts[j].y += ddy; o->pts[j].fx -= ddx; o->pts[j].fy -= ddy;   // shown smoothly
                lm = j;
            }
        }
        sn_resize(o);
        o->hfx += o->x - xx; o->hfy += o->y - yy;   // head eases onto the new point too
        o->x = xx; o->y = yy;
    } else if (cmd == 'p') {
        wfpr = 0; ping_ms = (float)(ctm - last_ping_mtm);
        lagging = 0;
    } else if (cmd == 'z') {
        if (dlen >= 3) real_flux_grd = U24;
    } else if (cmd == 'F') {
        if (dlen < 2) return;
        int sx = a[m++], sy = a[m++];
        while (m + 4 <= alen) { int cv = a[m++], rx = a[m++], ry = a[m++]; float rad = a[m++] / 5.0f; add_food(sx, sy, rx, ry, cv, rad, 0); }
    } else if (cmd == 'b' || cmd == 'f') {
        int sx, sy;
        if (dlen >= 5) { sx = a[m++]; sy = a[m++]; lfsx = sx; lfsy = sy; } else { sx = lfsx; sy = lfsy; }
        int rx = a[m++], ry = a[m++], cv;
        if (dlen == 4 || dlen == 6) { cv = a[m++]; lfcv = cv; } else cv = lfcv;
        float rad = a[m++] / 5.0f;
        add_food(sx, sy, rx, ry, cv, rad, cmd == 'b');
    } else if (cmd == 'c' || cmd == 'C' || cmd == '<') {
        int sx, sy, ebid = -1;
        if ((cmd == 'c' && dlen == 2) || (cmd == '<' && dlen == 4) || (cmd == 'C' && dlen == 2)) { sx = lfvsx; sy = lfvsy; }
        else { sx = a[m++]; sy = a[m++]; lfvsx = sx; lfvsy = sy; }
        int rx = a[m++], ry = a[m++];
        int id = sx << 24 | sy << 16 | rx << 8 | ry;
        if (cmd == '<') { ebid = U16; m += 2; lfesid = ebid; } else if (cmd == 'C') ebid = lfesid;
        for (int i = nfd - 1; i >= 0; i--) if (fd[i].id == id && !fd[i].eaten) {
            if (ebid >= 0 && get_snake(ebid)) { fd[i].eaten = 1; fd[i].ebid = ebid; fd[i].eat = 0; }
            else fd[i] = fd[--nfd];
            break;
        }
    } else if (cmd == 'w') {
        int sx = a[m++], sy = a[m++];
        for (int i = nfd - 1; i >= 0; i--) {
            int fx = (fd[i].id >> 24) & 255, fy = (fd[i].id >> 16) & 255;
            if (fx == sx && fy == sy) fd[i] = fd[--nfd];
        }
    } else if (cmd == 'j') {
        if (dlen < 6) return;
        int id = U16; m += 2;
        float xx = 1 + U16 * 3; m += 2; float yy = 1 + U16 * 3; m += 2;
        Prey *p = NULL; for (int i = 0; i < npr; i++) if (pr[i].id == id) { p = &pr[i]; break; }
        if (!p) return;
        if (dlen == 15) { p->dir = a[m] - 48; m++; p->ang = U24 * PI2 / 16777215.0f; m += 3; p->wang = U24 * PI2 / 16777215.0f; m += 3; p->sp = U16 / 1e3f; m += 2; }
        else if (dlen == 11) { p->ang = U24 * PI2 / 16777215.0f; m += 3; p->sp = U16 / 1e3f; m += 2; }
        else if (dlen == 12) { p->dir = a[m] - 48; m++; p->wang = U24 * PI2 / 16777215.0f; m += 3; p->sp = U16 / 1e3f; m += 2; }
        else if (dlen == 13) { p->dir = a[m] - 48; m++; p->ang = U24 * PI2 / 16777215.0f; m += 3; p->wang = U24 * PI2 / 16777215.0f; m += 3; }
        else if (dlen == 9) { p->ang = U24 * PI2 / 16777215.0f; m += 3; }
        else if (dlen == 10) { p->dir = a[m] - 48; m++; p->wang = U24 * PI2 / 16777215.0f; m += 3; }
        else if (dlen == 8) { p->sp = U16 / 1e3f; m += 2; }
        p->x = xx; p->y = yy;
    } else if (cmd == 'y') {
        if (dlen < 2) return;
        int id = U16; m += 2;
        if (dlen == 2) { for (int i = npr - 1; i >= 0; i--) if (pr[i].id == id) { pr[i] = pr[--npr]; break; } }
        else if (dlen == 4) {
            int ebid = U16; m += 2;
            for (int i = npr - 1; i >= 0; i--) if (pr[i].id == id) {
                if (get_snake(ebid)) { pr[i].eaten = 1; pr[i].ebid = ebid; pr[i].eat = 0; } else pr[i] = pr[--npr];
                break;
            }
        } else if (dlen >= 22 && npr < MAXPREY) {
            Prey *p = &pr[npr++]; memset(p, 0, sizeof *p);
            p->id = id; p->cv = a[m++] % NCOL;
            p->x = U24 / 5.0f; m += 3; p->y = U24 / 5.0f; m += 3;
            p->sz = a[m++] / 5.0f; p->dir = a[m++] - 48;
            p->wang = U24 * PI2 / 16777215.0f; m += 3;
            p->ang = U24 * PI2 / 16777215.0f; m += 3;
            p->sp = U16 / 1e3f; m += 2;
        }
    } else if (cmd == 'M' || cmd == 'V') {
        if (cmd == 'M') {
            if (dlen < 2) return;
            int sz = U16; m += 2;
            if (sz > MMS) sz = MMS;
            if (sz < 1) sz = 1;
            mmsz = sz; memset(mm, 0, sizeof mm);
        }
        int xx = mmsz - 1, yy = mmsz - 1;
        while (m < alen && yy >= 0) {
            int k = a[m++];
            if (k >= 128) {
                if (k == 255) { k = 126 * (m < alen ? a[m] : 0); m++; } else k -= 128;
                for (int i = 0; i < k; i++) { xx--; if (xx < 0) { xx = mmsz - 1; yy--; if (yy < 0) break; } }
            } else for (int i = 0; i < 7; i++) {
                if (k & (64 >> i)) { int j = yy * MMS + xx; mm[j] = cmd == 'M' ? 255 : (mm[j] ? 0 : 255); }
                xx--; if (xx < 0) { xx = mmsz - 1; yy--; if (yy < 0) break; }
            }
        }
        mm_have = 1;
    } else if (cmd == 'l') {
        if (dlen < 5) return;
        lb_pos = a[m++]; rank = U16; m += 2; slither_count = U16; m += 2;
        nlb = 0;
        while (m + 7 <= alen && nlb < 10) {
            int sct = U16; m += 2; float fam = U24 / 16777215.0f; m += 3;
            LB *e = &lb[nlb++];
            e->score = score_of(sct, fam); e->cv = a[m++] % 9;
            int nl = a[m++];
            if (lb_pos == nlb) snprintf(e->nk, sizeof e->nk, "%s", sv.nick[0] ? sv.nick : "you");
            else { int cp = nl < 24 ? nl : 24; if (m + cp > alen) cp = alen - m; if (cp < 0) cp = 0; memcpy(e->nk, a + m, cp); e->nk[cp] = 0;
                for (int i = 0; i < cp; i++) if ((unsigned char)e->nk[i] < 32 || (unsigned char)e->nk[i] > 126) e->nk[i] = '?'; }
            m += nl;
        }
    } else if (cmd == 'k') {
        kills++;
    } else if (cmd == 'v') {
        Snake *o = me();
        final_len = o ? score_of(o->sct, o->fam) : last_len;
        if (o) o->dead = 1;
        if (final_len > best_len) best_len = final_len;
        set_state(ST_DEAD);
    }
}

static uint8_t pkbuf[65536 + 64];
static void on_ws(const unsigned char *a, int len, void *ud) {
    (void)ud;
    if (!a) {   // connection opened: start the login handshake
        uint8_t one = 1; ws_send(&one, 1);
        uint8_t c2[2] = { 'c', 0 }; ws_send(c2, 2);
        return;
    }
    int m = 0;
    if (len <= 0) return;
    if (a[0] < 32) {   // several packets glued together
        while (m + 1 < len) {
            int l;
            if (a[m] < 32) { l = a[m] << 8 | a[m + 1]; m += 2; } else { l = a[m] - 32; m++; }
            if (l <= 0 || m + l > len) break;
            memcpy(pkbuf, a + m, l); memset(pkbuf + l, 0, 64);
            got_packet(pkbuf, l);
            if (state == ST_ERR) return;
            m += l;
        }
    } else {
        if (len > 65536) return;
        memcpy(pkbuf, a, len); memset(pkbuf + len, 0, 64);
        got_packet(pkbuf, len);
    }
}

#include "ai.h"
#include "buttons.h"

/* ================================================================ server list */
static void load_sos(const char *s, int len) {
    nsrv = 0;
    if (len < 2) return;
    int j = 1, cv = 0, cav = 0, n = 0, m = 0, active = 0;
    int ia[4], ni = 0, i6 = 0, pa[2], np = 0, aa[2], na = 0, clu = 0, ns = 0, sida[2];
    while (j < len) {
        int v = (s[j++] - 97 - cav) % 26; if (v < 0) v += 26;
        cv = cv * 16 + v; cav += 7;
        if (n == 1) {
            if (m == 0) { active = cv <= 26; m++; }
            else if (m == 1) { ia[ni++] = cv; if (ni == 4) m++; }
            else if (m == 2) { if (++i6 == 16) m++; }
            else if (m == 3) { pa[np++] = cv; if (np == 2) m++; }
            else if (m == 4) { aa[na++] = cv; if (na == 2) m++; }
            else if (m == 5) { clu = cv; m++; }
            else if (m == 6) {
                sida[ns] = cv;
                if (++ns == 2) {
                    if (nsrv < 512) {
                        Srv *o = &srv[nsrv++];
                        snprintf(o->ip, sizeof o->ip, "%d.%d.%d.%d", ia[0], ia[1], ia[2], ia[3]);
                        o->port = pa[0] * 256 + pa[1]; o->ac = aa[0] * 256 + aa[1]; o->clu = clu; o->active = active; o->sid = sida[0] * 256 + sida[1];
                    }
                    ni = i6 = np = na = ns = 0; m = 0;
                }
            }
            cv = 0; n = 0;
        } else n++;
    }
}

static void fetch_list(void) {
    static char txt[65536];
    nsrv = 0;
    int n = plat_http_get("http://slither.io/i80124.txt", txt, sizeof txt - 1);
    if (n <= 0) n = plat_http_get("https://slither.io/i80124.txt", txt, sizeof txt - 1);
    if (n > 0) { txt[n] = 0; while (n > 0 && (txt[n - 1] == '\n' || txt[n - 1] == '\r' || txt[n - 1] == ' ')) txt[--n] = 0; load_sos(txt, n); }
}
static void build_groups(void) {   // one row per server group, with ping and player count
    fetch_list();
    ngrp = 0;
    for (int i = 0; i < nsrv; i++) {
        if (!srv[i].active) continue;
        int g = -1; for (int k = 0; k < ngrp; k++) if (grp[k].clu == srv[i].clu) { g = k; break; }
        if (g < 0) { if (ngrp >= 32) continue; g = ngrp++; memset(&grp[g], 0, sizeof grp[g]); grp[g].clu = srv[i].clu; memcpy(grp[g].ip, srv[i].ip, 16); grp[g].ping = -1; grp[g].port0 = srv[i].port; }
        grp[g].players += srv[i].ac; grp[g].servers++;
    }
    const char *ips[32]; int ports[32], ms[32];
    for (int k = 0; k < ngrp; k++) { ips[k] = grp[k].ip; ports[k] = grp[k].port0; }
    if (ngrp) ws_ping_many(ips, ports, ngrp, 2500, ms);
    for (int k = 0; k < ngrp; k++) grp[k].ping = ms[k];
    for (int a = 0; a < ngrp; a++) for (int b = a + 1; b < ngrp; b++) {   // closest first, no answer last
        int pa = grp[a].ping < 0 ? 99999 : grp[a].ping, pb = grp[b].ping < 0 ? 99999 : grp[b].ping;
        if (pb < pa) { Group t = grp[a]; grp[a] = grp[b]; grp[b] = t; }
    }
    srv_list_ok = 1;
}
static const char *srv_label(char *b, int n) {
    if (sv.srvMode == 2 && sv.custom[0] && sv.customSid) snprintf(b, n, "Server #%d", sv.customSid);
    else if (sv.srvMode == 2 && sv.custom[0]) snprintf(b, n, "Server: %s", sv.custom);
    else if (sv.srvMode == 1) snprintf(b, n, "Server: group %d", sv.srvClu);
    else snprintf(b, n, "Server: Auto (closest)");
    return b;
}
static int pick_server(void) {
    // manual override from the SD card: sdmc:/3ds/Slither3DS/server.txt  ->  "1.2.3.4:444"
    char ov[64];
    int ol = plat_read_file("server.txt", ov, sizeof ov - 1);
    if (ol > 0) {
        ov[ol] = 0; char *c = strchr(ov, ':');
        if (c) { *c = 0; snprintf(server_ip, sizeof server_ip, "%s", ov); server_port = atoi(c + 1); if (server_port > 0) return 0; }
    }
    if (sv.srvMode == 2 && sv.custom[0]) {   // custom server typed in the server menu
        char tmp[32]; snprintf(tmp, sizeof tmp, "%s", sv.custom); char *c = strchr(tmp, ':');
        if (c) { *c = 0; int pt = atoi(c + 1); if (pt > 0) { snprintf(server_ip, sizeof server_ip, "%s", tmp); server_port = pt; return 0; } }
    }
    fetch_list();
    if (sv.srvMode == 1) {   // a server group picked in the server menu
        int tot = 0;
        for (int i = 0; i < nsrv; i++) if (srv[i].active && srv[i].clu == sv.srvClu) tot += srv[i].ac + 5;
        if (tot > 0) {
            int r = rand() % tot, pick = -1;
            for (int i = 0; i < nsrv; i++) if (srv[i].active && srv[i].clu == sv.srvClu) { r -= srv[i].ac + 5; if (r < 0) { pick = i; break; } }
            if (pick >= 0) { memcpy(server_ip, srv[pick].ip, sizeof srv[pick].ip); server_port = srv[pick].port; last_cluster = sv.srvClu; return 0; }
        }
    }
    if (nsrv == 0) {   // could not download the list: known server as a fallback
        snprintf(server_ip, sizeof server_ip, "15.204.212.200"); server_port = 444; return 0;
    }
    // one representative server per cluster, then race TCP connects to find the closest
    const char *ips[16]; int ports[16], clus[16], nc = 0;
    for (int i = 0; i < nsrv && nc < 16; i++) {
        if (!srv[i].active) continue;
        int dup = 0; for (int k = 0; k < nc; k++) if (clus[k] == srv[i].clu) dup = 1;
        if (dup) continue;
        ips[nc] = srv[i].ip; ports[nc] = srv[i].port; clus[nc] = srv[i].clu; nc++;
    }
    int best = nc ? ws_fastest(ips, ports, nc, 2500) : -1;
    int cl = best >= 0 ? clus[best] : (nc ? clus[0] : srv[0].clu);
    last_cluster = cl;
    int tot = 0;
    for (int i = 0; i < nsrv; i++) if (srv[i].active && srv[i].clu == cl) tot += srv[i].ac + 5;
    int r = tot > 0 ? rand() % tot : 0, pick = -1;
    for (int i = 0; i < nsrv; i++) if (srv[i].active && srv[i].clu == cl) { r -= srv[i].ac + 5; if (r < 0) { pick = i; break; } }
    if (pick < 0) pick = 0;
    memcpy(server_ip, srv[pick].ip, sizeof srv[pick].ip); server_port = srv[pick].port;
    return 0;
}

/* ================================================================ simulation */
static void sim_step(float dt) {
    float vfr = dt / 8.0f; if (vfr > 5) vfr = 5;
    if (!lagging && wfpr && ctm - last_ping_mtm > 750) lagging = 1;
    if (lagging) { lag_mult -= 0.05f * vfr; if (lag_mult < .2f) lag_mult = .2f; }
    else if (lag_mult < 1) { lag_mult += 0.05f * vfr; if (lag_mult > 1) lag_mult = 1; }
    vfr *= lag_mult;
    flux_grd += (real_flux_grd - flux_grd) * fminf(1, 0.02f * vfr);

    for (int i = nsn - 1; i >= 0; i--) {
        Snake *o = &sn[i];
        float mang = mamu * vfr * o->scang * o->spang;
        float csp = o->sp * vfr / 4.0f; if (csp > o->msl) csp = o->msl;
        if (o->dir == 1) { o->ang = wrapang(o->ang - mang); if (angdiff(o->wang - o->ang) > 0) { o->ang = o->wang; o->dir = 0; } }
        else if (o->dir == 2) { o->ang = wrapang(o->ang + mang); if (angdiff(o->wang - o->ang) < 0) { o->ang = o->wang; o->dir = 0; } }
        else o->ang = o->wang;
        // move the head forward between server updates, but never run far ahead of the body
        // (after you die, or when updates stop, snakes would otherwise stretch into long lines)
        if (!o->dead && (state == ST_PLAY || offline) && o->np > 0) {
            const BP *lp = &o->pts[o->np - 1]; float ddx = o->x - lp->x, ddy = o->y - lp->y;
            if (ddx * ddx + ddy * ddy < (o->msl * 1.3f) * (o->msl * 1.3f)) { o->x += cosf(o->ang) * csp; o->y += sinf(o->ang) * csp; }
        }
        float ed = angdiff(o->eang - o->ehang); o->ehang = wrapang(o->ehang + ed * fminf(1, 0.2f * vfr));
        {   // smoothing: offsets fade, the tail slides along with the head
            float k = fminf(1, 0.12f * vfr);
            for (int j = 0; j < o->np; j++) { BP *q = &o->pts[j]; if (q->fx != 0 || q->fy != 0) { q->fx -= q->fx * k; q->fy -= q->fy * k; if (fabsf(q->fx) + fabsf(q->fy) < 0.05f) q->fx = q->fy = 0; } }
            o->hfx -= o->hfx * k; o->hfy -= o->hfy * k;
            if (o->np >= 2 && !o->growing) {
                const BP *last = &o->pts[o->np - 1]; float msl = o->msl > 1 ? o->msl : 42;
                float fh = sqrtf((o->x - last->x) * (o->x - last->x) + (o->y - last->y) * (o->y - last->y)) / msl; if (fh > 1) fh = 1;
                float d = fh - o->tr;   // catch up smoothly, a bit faster when far behind (bursts of updates)
                if (d > 0) { float st = (0.05f + 0.10f * d) * vfr; o->tr += st < d ? st : d; }
            }
            if (o->tr >= 0) o->hasGhost = 0;
            else if (o->hasGhost > (int)ceilf(-o->tr)) o->hasGhost = (int)ceilf(-o->tr);
        }
        if (o->dead) { o->dead_amt += vfr * 0.03f; if (o->dead_amt >= 1) { if (o->id == my_id) my_id = -1; sn_remove(i); continue; } }
        else if (o->alive_amt < 1) { o->alive_amt += vfr * 0.02f; if (o->alive_amt > 1) o->alive_amt = 1; }
    }
    for (int i = npr - 1; i >= 0; i--) {
        Prey *p = &pr[i];
        float mang = mamu2 * vfr, csp = p->sp * vfr / 4;
        if (p->dir == 1) { p->ang = wrapang(p->ang - mang); if (angdiff(p->wang - p->ang) > 0) { p->ang = p->wang; p->dir = 0; } }
        else if (p->dir == 2) { p->ang = wrapang(p->ang + mang); if (angdiff(p->wang - p->ang) < 0) { p->ang = p->wang; p->dir = 0; } }
        else p->ang = p->wang;
        p->x += cosf(p->ang) * csp; p->y += sinf(p->ang) * csp;
        if (p->eaten) {
            p->eat += vfr / 47; Snake *o = get_snake(p->ebid);
            if (p->eat >= 1 || !o) { pr[i] = pr[--npr]; continue; }
            p->x += (o->x - p->x) * p->eat * 0.3f; p->y += (o->y - p->y) * p->eat * 0.3f;
        }
    }
    for (int i = nfd - 1; i >= 0; i--) {
        Food *f = &fd[i];
        if (f->grow < 1) { f->grow += vfr / 50; if (f->grow > 1) f->grow = 1; }
        f->wob += vfr * 0.02f;
        if (f->eaten) {
            f->eat += vfr / 41; Snake *o = get_snake(f->ebid);
            if (f->eat >= 1 || !o) { fd[i] = fd[--nfd]; continue; }
            float k = f->eat * f->eat;
            f->x += (o->x - f->x) * k * 0.5f; f->y += (o->y - f->y) * k * 0.5f;
        }
    }
    Snake *o = me();
    if (o) last_len = score_of(o->sct, o->fam);
    if (o) { view_x += (o->x - view_x) * fminf(1, 0.35f * vfr); view_y += (o->y - view_y) * fminf(1, 0.35f * vfr); }
    // zoom like the official client: zoom out as you grow
    float target = 0.64285714f + 0.514285714f / fmaxf(1, ((o ? o->sct : 2) + 16) / 36.0f);
    gsc_cur += (target - gsc_cur) * fminf(1, 0.02f * vfr);
}

static void send_input(void) {
    Snake *o = me();
    if (!o) return;
    if (!wfpr && ctm - last_ping_mtm > 250) { last_ping_mtm = ctm; wfpr = 1; uint8_t b = 251; net_send(&b, 1); }
    if (md != boosting && ctm - last_accel_mtm > 150) { md = boosting; last_accel_mtm = ctm; uint8_t b = md ? 253 : 254; net_send(&b, 1); }
    o->eang = want_ang;
    if (ctm - last_e_mtm > 50) {
        float an = wrapang(want_ang);
        int sang = (int)floorf(251 * an / PI2); if (sang > 250) sang = 250;
        if (sang != lsang) { last_e_mtm = ctm; lsang = sang; uint8_t b = (uint8_t)sang; net_send(&b, 1); }
    }
}

/* ================================================================ drawing helpers */
static inline void pset(uint16_t *fb, int fw, int x, int y, uint16_t c) { if ((unsigned)x < (unsigned)fw && (unsigned)y < 240u) PX(fb, x, y) = c; }
static inline void pblend(uint16_t *fb, int fw, int x, int y, uint16_t c, int a) { if ((unsigned)x < (unsigned)fw && (unsigned)y < 240u) { uint16_t *p = &PX(fb, x, y); *p = mix565(*p, c, a); } }
static void panel(uint16_t *fb, int fw, int x, int y, int w, int h, uint16_t c, int a, int r) {
    for (int xx = 0; xx < w; xx++) for (int yy = 0; yy < h; yy++) {
        int cx = xx < r ? r - xx : xx >= w - r ? xx - (w - r - 1) : 0, cy = yy < r ? r - yy : yy >= h - r ? yy - (h - r - 1) : 0;
        if (cx && cy && cx * cx + cy * cy > r * r) continue;
        pblend(fb, fw, x + xx, y + yy, c, a);
    }
}
static int textw(const Font *f, const char *s) { int w = 0; for (; *s; s++) { int g = (unsigned char)*s - 32; if (g < 0 || g > 94) g = 31; w += f->w[g] - 1; } return w; }
static void text(uint16_t *fb, int fw, const Font *f, int x, int y, const char *s, uint16_t c) {
    for (; *s; s++) {
        int g = (unsigned char)*s - 32; if (g < 0 || g > 94) g = 31;
        int w = f->w[g]; const unsigned char *p = f->px + f->off[g];
        if (x > -w && x < fw) for (int gy = 0; gy < f->h; gy++) for (int gx = 0; gx < w; gx++) { int a = p[gy * w + gx]; if (a) pblend(fb, fw, x + gx, y + gy, c, a * 17); }
        x += w - 1;
    }
}
static void textsh(uint16_t *fb, int fw, const Font *f, int x, int y, const char *s, uint16_t c) { text(fb, fw, f, x + 1, y + 1, s, 0); text(fb, fw, f, x, y, s, c); }
static void textc(uint16_t *fb, int fw, const Font *f, int cx, int y, const char *s, uint16_t c) { textsh(fb, fw, f, cx - textw(f, s) / 2, y, s, c); }
static int textwrap(uint16_t *fb, int fw, const Font *f, int x, int y, int maxw, const char *s, uint16_t c, int center) {
    char line[128]; int n = 0, lines = 0; const char *p = s;
    while (*p) {
        const char *we = p; while (*we && *we != ' ') we++;
        char t[128]; int tl = n; memcpy(t, line, n); if (tl) t[tl++] = ' '; int wl = (int)(we - p); if (tl + wl > 126) wl = 126 - tl; memcpy(t + tl, p, wl); t[tl + wl] = 0;
        if (n && textw(f, t) > maxw) { line[n] = 0; if (center) textc(fb, fw, f, x, y + lines * (f->h + 1), line, c); else textsh(fb, fw, f, x, y + lines * (f->h + 1), line, c); lines++; n = 0; continue; }
        memcpy(line, t, tl + wl + 1); n = tl + wl; p = *we ? we + 1 : we;
    }
    if (n) { line[n] = 0; if (center) textc(fb, fw, f, x, y + lines * (f->h + 1), line, c); else textsh(fb, fw, f, x, y + lines * (f->h + 1), line, c); lines++; }
    return lines;
}

// shaded ball like the snakes in slither.io: dark rim, bright middle, little highlight
static uint16_t shade_tab[64][17];
static int shade_ok;
static void shade_init(void) {
    for (int c = 0; c < NCOL; c++) for (int t = 0; t <= 16; t++) {
        float d = t / 16.0f;     // 0 center .. 1 edge (squared distance)
        float k = 1.08f - 0.62f * d * d * d - 0.18f * d;
        int r = (int)(COLR[c][0] * k), g = (int)(COLR[c][1] * k), b = (int)(COLR[c][2] * k);
        shade_tab[c][t] = RGB(clampi(r, 0, 255), clampi(g, 0, 255), clampi(b, 0, 255));
    }
    shade_ok = 1;
}
static void ball(uint16_t *fb, int fw, float cx, float cy, float r, int col, int alpha) {
    if (r < 0.6f) r = 0.6f;
    int x0 = (int)floorf(cx - r), x1 = (int)ceilf(cx + r), y0 = (int)floorf(cy - r), y1 = (int)ceilf(cy + r);
    if (x1 < 0 || x0 >= fw || y1 < 0 || y0 >= 240) return;
    x0 = clampi(x0, 0, fw - 1); x1 = clampi(x1, 0, fw - 1); y0 = clampi(y0, 0, 239); y1 = clampi(y1, 0, 239);
    float r2 = r * r, ir = 16.0f / r2;
    const uint16_t *tab = shade_tab[col];
    float hx = cx - r * 0.3f, hy = cy - r * 0.35f, hr2 = r2 * 0.12f;
    for (int x = x0; x <= x1; x++) {
        float dx = x + 0.5f - cx, dx2 = dx * dx;
        if (dx2 > r2) continue;
        uint16_t *colp = fb + x * 240;
        float hdx = x + 0.5f - hx; hdx *= hdx;
        for (int y = y0; y <= y1; y++) {
            float dy = y + 0.5f - cy, d2 = dx2 + dy * dy;
            if (d2 > r2) continue;
            int t = (int)(d2 * ir); if (t > 16) t = 16;
            uint16_t c = tab[t];
            float hy2 = y + 0.5f - hy; hy2 = hdx + hy2 * hy2;
            if (hy2 < hr2 && r > 3) c = mix565(c, 0xFFFF, (int)(70 * (1 - hy2 / hr2)));
            // soft anti-aliased rim
            int a = alpha;
            float e = r2 - d2; if (e < r) a = (int)(a * e / r);
            uint16_t *p = colp + 239 - y;
            *p = a >= 256 ? c : mix565(*p, c, a);
        }
    }
}
static void glow(uint16_t *fb, int fw, float cx, float cy, float r, uint16_t c, int strength) {
    int x0 = (int)(cx - r), x1 = (int)(cx + r) + 1, y0 = (int)(cy - r), y1 = (int)(cy + r) + 1;
    if (x1 < 0 || x0 >= fw || y1 < 0 || y0 >= 240) return;
    x0 = clampi(x0, 0, fw - 1); x1 = clampi(x1, 0, fw - 1); y0 = clampi(y0, 0, 239); y1 = clampi(y1, 0, 239);
    float r2 = r * r;
    for (int x = x0; x <= x1; x++) for (int y = y0; y <= y1; y++) {
        float dx = x + .5f - cx, dy = y + .5f - cy, d2 = dx * dx + dy * dy;
        if (d2 >= r2) continue;
        float k = 1 - d2 / r2; k *= k;
        uint16_t *p = &PX(fb, x, y); *p = add565(*p, c, (int)(strength * k));
    }
}
static void disc(uint16_t *fb, int fw, float cx, float cy, float r, uint16_t c, int alpha) {
    int x0 = (int)(cx - r - 1), x1 = (int)(cx + r + 1), y0 = (int)(cy - r - 1), y1 = (int)(cy + r + 1);
    float r2 = r * r;
    for (int x = x0; x <= x1; x++) for (int y = y0; y <= y1; y++) {
        float dx = x + .5f - cx, dy = y + .5f - cy, d = sqrtf(dx * dx + dy * dy);
        float a = r + 0.5f - d; if (a <= 0) continue; if (a > 1) a = 1;
        (void)r2; pblend(fb, fw, x, y, c, (int)(alpha * a));
    }
}

/* ================================================================ background */
#define HEXW 104
#define HEXH 180
static uint16_t hextile[HEXW * HEXH];
static void hex_init(void) {
    // pointy hexagons, size 60 world units; tile covers 104 x 180 world units
    const float s = 60.0f, w = 1.7320508f * s;
    for (int ty = 0; ty < HEXH; ty++) for (int tx = 0; tx < HEXW; tx++) {
        float x = tx + 0.5f, y = ty + 0.5f;
        // candidate centers
        float cxs[5] = { 0, w, w / 2, 0, w }, cys[5] = { 0, 0, s * 1.5f, s * 3, s * 3 };
        float bd = 1e9f, bx = 0, by = 0;
        for (int k = 0; k < 5; k++) { float dx = x - cxs[k], dy = y - cys[k], d = dx * dx + dy * dy; if (d < bd) { bd = d; bx = dx; by = dy; } }
        // hex distance (0 at centre, 1 at edge)
        float ax = fabsf(bx), ay = fabsf(by);
        float hd = fmaxf(ax / (w / 2), (ax * 0.5f + ay * 0.8660254f) / (w / 2));
        int base = 30;
        float lit = 0.92f + 0.16f * (-by / s);       // a little lighter at the top of each hexagon
        int v;
        if (hd > 0.86f) v = 11;                       // dark gap between hexagons
        else if (hd > 0.80f) v = (int)(11 + (0.86f - hd) / 0.06f * (base - 11));
        else v = (int)(base * lit);
        v = clampi(v, 0, 255);
        hextile[ty * HEXW + tx] = RGB(v, v + 1, v + 3);
    }
}
static float cam_scale(void) { return gsc_cur * user_zoom * 0.47f; }
static void draw_world_bg(uint16_t *fb, float vx, float vy, float sc) {
    float inv = 1.0f / sc;
    float cx = grd, cy = grd, fr2 = flux_grd * flux_grd;
    float wy0 = vy - 120 * inv;
    // tile repeats every 104 x 180 world units (approximately: 103.92 x 180)
    const float TWW = 103.923f, THW = 180.0f;
    float uy0 = fmodf(wy0, THW); if (uy0 < 0) uy0 += THW;
    int near_edge = 0;
    { float dx = vx - cx, dy = vy - cy, d = sqrtf(dx * dx + dy * dy); if (d + 260 * inv > flux_grd) near_edge = 1; }
    for (int x = 0; x < 400; x++) {
        float wx = vx + (x - 200) * inv;
        float ux = fmodf(wx, TWW); if (ux < 0) ux += TWW;
        int tx = (int)(ux * (HEXW / TWW)); if (tx >= HEXW) tx = HEXW - 1;
        const uint16_t *col = hextile + tx;
        uint16_t *dst = fb + x * 240;
        float uy = uy0; float dxw = wx - cx, dx2 = dxw * dxw;
        for (int y = 0; y < 240; y++) {
            int ty = (int)uy; if (ty >= HEXH) ty -= HEXH;
            uint16_t c = col[ty * HEXW];
            if (near_edge) {
                float dyw = wy0 + y * inv - cy;
                if (dx2 + dyw * dyw > fr2) c = mix565(c, RGB(110, 10, 10), 120);
            }
            dst[239 - y] = c;
            uy += inv; if (uy >= THW) uy -= THW;
        }
    }
}

/* ================================================================ world rendering */
static void draw_snake(uint16_t *fb, Snake *o, float vx, float vy, float sc) {
    if (o->np < 1) return;
    float R = 14.5f * o->sc;                 // body radius in world units
    float rp = R * sc;                       // in pixels
    int alpha = 256;
    if (o->dead) alpha = (int)(256 * (1 - o->dead_amt));
    else if (o->alive_amt < 1) alpha = (int)(256 * o->alive_amt);
    if (alpha <= 4) return;
    {   // whole snake off screen? (cheap check before building its path)
        float m2 = R + 80, ax0 = vx - (200 + 8) / sc - m2, ax1 = vx + (200 + 8) / sc + m2, ay0 = vy - (120 + 8) / sc - m2, ay1 = vy + (120 + 8) / sc + m2;
        int vis = o->x >= ax0 && o->x <= ax1 && o->y >= ay0 && o->y <= ay1;
        for (int i = 0; i < o->np && !vis; i++) if (o->pts[i].x >= ax0 && o->pts[i].x <= ax1 && o->pts[i].y >= ay0 && o->pts[i].y <= ay1) vis = 1;
        if (!vis) return;
    }
    float sep = fmaxf(4.5f, 6 * o->sc);      // spacing of the round segments (world)
    float step = sep;
    if (step * sc < rp * 0.45f) step = rp * 0.45f / sc;
    if (step * sc < 1.2f) step = 1.2f / sc;
    float marg = rp + 4;
    // circles sit at fixed spots along the body (counted from the original tail), so the
    // stripes don't crawl, and the tail glides toward the next point as the head moves
    float hx0 = o->x + o->hfx, hy0 = o->y + o->hfy;       // displayed head
    // path from the head back to the (smoothly sliding) tail end, using the eased display positions
    static float qx[4200], qy[4200]; int nq = 0;
    float tr = o->tr; if (tr < -o->hasGhost) tr = (float)-o->hasGhost; if (tr > o->np - 1) tr = (float)(o->np - 1);
    qx[nq] = hx0; qy[nq] = hy0; nq++;
    int ti = (int)floorf(tr); float tt = tr - ti;          // tail end lies between P(ti) and P(ti+1)
    for (int i = o->np - 1; i > ti && nq < 4190; i--) {
        const BP *q = i >= 0 ? &o->pts[i] : &o->ghost[(-i - 1) > 7 ? 7 : (-i - 1)];
        qx[nq] = q->x + q->fx; qy[nq] = q->y + q->fy; nq++;
    }
    {   // the tail end itself
        const BP *a0 = ti >= 0 ? &o->pts[ti] : &o->ghost[(-ti - 1) > 7 ? 7 : (-ti - 1)];
        const BP *b0 = ti + 1 >= 0 ? &o->pts[ti + 1 < o->np ? ti + 1 : o->np - 1] : &o->ghost[(-(ti + 1) - 1) > 7 ? 7 : (-(ti + 1) - 1)];
        qx[nq] = a0->x + a0->fx + (b0->x + b0->fx - a0->x - a0->fx) * tt; qy[nq] = a0->y + a0->fy + (b0->y + b0->fy - a0->y - a0->fy) * tt; nq++;
    }
    // circles placed every "step" from the head, coloured by distance from the head (like the real game,
    // so the pattern travels with the snake); drawn tail first so the head ends up on top
    static float cxs[6000], cys[6000]; static uint8_t ccs[6000]; int n = 0;
    float acc = 0, dist = 0;
    for (int i = 0; i + 1 < nq && n < 6000; i++) {
        float dx = qx[i + 1] - qx[i], dy = qy[i + 1] - qy[i], L = sqrtf(dx * dx + dy * dy);
        if (L < 0.0001f) continue;
        float t = acc;
        while (t <= L && n < 6000) {
            float wx = qx[i] + dx * (t / L), wy = qy[i] + dy * (t / L);
            float sx = 200 + (wx - vx) * sc, sy = 120 + (wy - vy) * sc;
            int k = (int)((dist + t) / sep);
            if (sx > -marg && sx < 400 + marg && sy > -marg && sy < 240 + marg) { cxs[n] = sx; cys[n] = sy; ccs[n] = o->pat[k % o->patn]; n++; }
            t += step;
        }
        acc = t - L; dist += L;
    }
    for (int i = n - 1; i >= 1; i--) ball(fb, 400, cxs[i], cys[i], rp, ccs[i], alpha);
    // head
    float hx = 200 + (hx0 - vx) * sc, hy = 120 + (hy0 - vy) * sc;
    if (hx < -marg || hx > 400 + marg || hy < -marg || hy > 240 + marg) return;
    ball(fb, 400, hx, hy, rp, o->pat[0], alpha);
    // eyes
    float ea = o->ehang, ca = cosf(o->ang), sa = sinf(o->ang);
    float ed = 6 * o->sc * sc, ef = 5 * o->sc * sc, er = fmaxf(1.1f, 5.6f * o->sc * sc), pr2 = fmaxf(0.7f, 3.4f * o->sc * sc);
    for (int s = -1; s <= 1; s += 2) {
        float ex = hx + ca * ef - sa * ed * s, ey = hy + sa * ef + ca * ed * s;
        disc(fb, 400, ex, ey, er, 0xFFFF, alpha);
        float po = (er - pr2) * 0.9f;
        disc(fb, 400, ex + cosf(ea) * po, ey + sinf(ea) * po, pr2, RGB(10, 10, 10), alpha);
    }
}

static void draw_world(uint16_t *fb) {
    float sc = cam_scale();
    float vx = view_x, vy = view_y;
    draw_world_bg(fb, vx, vy, sc);
    // food
    float inv = 1 / sc;
    float x0 = vx - 210 * inv, x1 = vx + 210 * inv, y0 = vy - 130 * inv, y1 = vy + 130 * inv;
    for (int i = 0; i < nfd; i++) {
        Food *f = &fd[i];
        if (f->x < x0 || f->x > x1 || f->y < y0 || f->y > y1) continue;
        float sx = 200 + (f->x + cosf(f->wob) * 3 - vx) * sc, sy = 120 + (f->y + sinf(f->wob * 1.3f) * 3 - vy) * sc;
        float k = f->grow * (f->eaten ? 1 - f->eat : 1);
        float r = f->sz * 0.45f * sc * k + 0.6f;
        uint16_t c = RGB(COLR[f->cv][0], COLR[f->cv][1], COLR[f->cv][2]);
        glow(fb, 400, sx, sy, r * 3.2f + 1.5f, c, 95);
        disc(fb, 400, sx, sy, r, mix565(c, 0xFFFF, 90), 256);
    }
    for (int i = 0; i < npr; i++) {
        Prey *p = &pr[i];
        if (p->x < x0 || p->x > x1 || p->y < y0 || p->y > y1) continue;
        float sx = 200 + (p->x - vx) * sc, sy = 120 + (p->y - vy) * sc;
        float r = p->sz * 0.5f * sc + 1;
        uint16_t c = RGB(COLR[p->cv][0], COLR[p->cv][1], COLR[p->cv][2]);
        glow(fb, 400, sx, sy, r * 4, c, 140);
        disc(fb, 400, sx, sy, r, mix565(c, 0xFFFF, 120), 256);
    }
    // snakes: others first, me on top
    Snake *mine = me();
    for (int i = 0; i < nsn; i++) if (&sn[i] != mine) draw_snake(fb, &sn[i], vx, vy, sc);
    if (mine) draw_snake(fb, mine, vx, vy, sc);
    // names
    for (int i = 0; i < nsn; i++) {
        Snake *o = &sn[i];
        if (o == mine || !o->nk[0] || o->dead) continue;
        float hx = 200 + (o->x + o->hfx - vx) * sc, hy = 120 + (o->y + o->hfy - vy) * sc + 14.5f * o->sc * sc + 4;
        if (hx < -60 || hx > 460 || hy < -20 || hy > 250) continue;
        int w = textw(&F_SMALL, o->nk);
        text(fb, 400, &F_SMALL, (int)hx - w / 2, (int)hy, o->nk, RGB(170, 170, 170));
    }
}

/* ================================================================ title art & UI */
static void blit_art(uint16_t *fb) {
    for (int x = 0; x < 400; x++) memcpy(&PX(fb, x, 239), &TITLE_ART[x * 240], 240 * 2);
}
static void button(uint16_t *fb, int x, int y, int w, int h, const char *label, int hot, uint16_t c) {
    panel(fb, 320, x, y + 3, w, h, 0, 110, h / 2);
    panel(fb, 320, x, y, w, h, hot ? mix565(c, 0xFFFF, 50) : c, 256, h / 2);
    panel(fb, 320, x + 4, y + 2, w - 8, h / 2 - 2, 0xFFFF, 40, h / 4);
    textc(fb, 320, &F_MENU, x + w / 2, y + (h - F_MENU.h) / 2, label, 0xFFFF);
}
static void img_button(uint16_t *fb, int x0, int y0, int w, int h, const uint16_t *c, const uint8_t *a) {
    for (int y = 0; y < h; y++) for (int x = 0; x < w; x++) {
        int al = a[y * w + x]; if (!al) continue;
        int px = x0 + x, py = y0 + y; if ((unsigned)px >= 320u || (unsigned)py >= 240u) continue;
        uint16_t *d = &PX(fb, px, py); *d = al >= 250 ? c[y * w + x] : mix565(*d, c[y * w + x], al + 1);
    }
}
static int hit(int tx, int ty, int x, int y, int w, int h) { return tx >= x && tx < x + w && ty >= y && ty < y + h; }

static void draw_skin_preview(uint16_t *fb, int cx, int cy, int skin, float t) {
    Snake o; memset(&o, 0, sizeof o);
    sn_set_skin(&o, skin);
    o.sc = 1.6f;
    float rp = 14.5f * o.sc * 0.42f;
    float pts[60][2]; int n = 0;
    for (int i = 0; i < 26; i++) { float u = i / 25.0f; pts[n][0] = cx - 80 + u * 150; pts[n][1] = cy + sinf(u * 6.0f - t * 0.004f) * 12; n++; }
    for (int i = 0; i < n; i++) ball(fb, 320, pts[i][0], pts[i][1], rp, o.pat[(n - 1 - i) % o.patn], 256);
    float hx = pts[n - 1][0], hy = pts[n - 1][1];
    for (int s = -1; s <= 1; s += 2) { disc(fb, 320, hx + 2, hy + s * 4.5f, 3.6f, 0xFFFF, 256); disc(fb, 320, hx + 3.5f, hy + s * 4.5f, 2.0f, RGB(10, 10, 10), 256); }
}

static uint16_t bgb[320 * 240]; static int bgb_ok;
static void bg_bottom(uint16_t *fb) {
    if (!bgb_ok) {
        for (int x = 0; x < 320; x++) for (int y = 0; y < 240; y++) {
            int tx = (x * 2) % HEXW, ty = (y * 2) % HEXH;
            PX(bgb, x, y) = mix565(hextile[ty * HEXW + tx], RGB(40, 50, 110), 40);
        }
        bgb_ok = 1;
    }
    memcpy(fb, bgb, sizeof bgb);
}

/* ================================================================ menu music (4-bit IMA ADPCM, stereo 22050 Hz) */
static const uint8_t *mus; static uint32_t mus_frames, mus_pos;
static int mus_pl, mus_il, mus_pr, mus_ir;
static float mus_vol;               // 0..1, fades in/out
static const int ima_step[89] = {7,8,9,10,11,12,13,14,16,17,19,21,23,25,28,31,34,37,41,45,50,55,60,66,73,80,88,97,107,118,130,143,157,173,190,209,230,253,279,307,337,371,408,449,494,544,598,658,724,796,876,963,1060,1166,1282,1411,1552,1707,1878,2066,2272,2499,2749,3024,3327,3660,4026,4428,4871,5358,5894,6484,7132,7845,8630,9493,10442,11487,12635,13899,15289,16818,18500,20350,22385,24623,27086,29794,32767};
static const int ima_idx[16] = {-1,-1,-1,-1,2,4,6,8,-1,-1,-1,-1,2,4,6,8};
static inline int ima_dec(int code, int *pred, int *idx) {
    int step = ima_step[*idx], dq = step >> 3;
    if (code & 4) dq += step; if (code & 2) dq += step >> 1; if (code & 1) dq += step >> 2;
    *pred += (code & 8) ? -dq : dq;
    if (*pred > 32767) *pred = 32767; else if (*pred < -32768) *pred = -32768;
    *idx += ima_idx[code]; if (*idx < 0) *idx = 0; else if (*idx > 88) *idx = 88;
    return *pred;
}
void game_set_music(const void *data, unsigned size) {
    const uint8_t *d = data;
    if (!d || size < 8 || memcmp(d, "IMA2", 4)) return;
    uint32_t n = d[4] | d[5] << 8 | d[6] << 16 | (uint32_t)d[7] << 24;
    if (n > size - 8) n = size - 8;
    mus = d + 8; mus_frames = n; mus_pos = 0; mus_pl = mus_il = mus_pr = mus_ir = 0;
}
static int music_wanted(void) { return !sv.nomusic && state != ST_PLAY; }
void game_audio(int16_t *out, int frames) {
    float target = music_wanted() ? 1.0f : 0.0f;
    for (int i = 0; i < frames; i++) {
        if ((i & 63) == 0) { float d = target - mus_vol; mus_vol += d > 0 ? fminf(d, 0.0015f * 64) : fmaxf(d, -0.003f * 64); }
        if (!mus || mus_vol <= 0.001f) { out[i * 2] = out[i * 2 + 1] = 0; continue; }
        if (mus_pos >= mus_frames) { mus_pos = 0; mus_pl = mus_il = mus_pr = mus_ir = 0; }
        uint8_t b = mus[mus_pos++];
        int l = ima_dec(b & 15, &mus_pl, &mus_il), r = ima_dec(b >> 4, &mus_pr, &mus_ir);
        float v = mus_vol * 0.8f;
        out[i * 2] = (int16_t)(l * v); out[i * 2 + 1] = (int16_t)(r * v);
    }
}

/* ================================================================ public API */
void game_init(const void *save, int savelen) {
    memset(&sv, 0, sizeof sv);
    if (save && savelen >= SAVE_V1 && !memcmp(save, "SL3D", 4)) memcpy(&sv, save, savelen < (int)sizeof sv ? savelen : (int)sizeof sv);
    else { memcpy(sv.magic, "SL3D", 4); sv.skin = rand() % 9; sv.zoom = 10; sv.aiDiff = 1; }
    sv.nick[24] = 0; sv.custom[23] = 0; if (sv.srvMode > 2) sv.srvMode = 0; if (sv.aiDiff > 2) sv.aiDiff = 1;
    if (sv.zoom < 6 || sv.zoom > 20) sv.zoom = 10;
    user_zoom = sv.zoom / 10.0f;
    set_mscps(411);
    shade_init(); hex_init();
}

static void start_play(void) {
    ai_stop();
    stayed = 0;
    reset_world();
    errmsg[0] = 0;
    set_state(ST_FIND);
}

int game_update(const GInput *in, float dt) {
    ctm += dt; stime += dt;
    int tap = in->touching && !touch_was;
    touch_was = in->touching;
    skin_prev_anim += (int)dt;

    switch (state) {
    case ST_TITLE: {
        if (in->down & (K_DLEFT | K_L)) { sv.skin = (sv.skin + NSKIN - 1) % NSKIN; sv_dirty = 1; }
        if (in->down & (K_DRIGHT | K_R)) { sv.skin = (sv.skin + 1) % NSKIN; sv_dirty = 1; }
        if (in->down & K_Y) { if (plat_keyboard(sv.nick, 25, "Nickname")) sv_dirty = 1; }
        if (tap) {
            if (hit(in->tx, in->ty, 30, 8, 260, 32)) { if (plat_keyboard(sv.nick, 25, "Nickname")) sv_dirty = 1; }
            else if (hit(in->tx, in->ty, 4, 46, 42, 46)) { sv.skin = (sv.skin + NSKIN - 1) % NSKIN; sv_dirty = 1; }
            else if (hit(in->tx, in->ty, 274, 46, 42, 46)) { sv.skin = (sv.skin + 1) % NSKIN; sv_dirty = 1; }
            else if (hit(in->tx, in->ty, 6, 104, BTN_ONLINE_W, BTN_ONLINE_H)) start_play();
            else if (hit(in->tx, in->ty, 162, 104, BTN_AI_W, BTN_AI_H)) { ai_begin(); break; }
            else if (hit(in->tx, in->ty, 50, 196, 220, 22)) { set_state(ST_SRVLOAD); break; }
        }
        if (in->down & K_X) { set_state(ST_SRVLOAD); break; }
        if (in->down & K_SELECT) { sv.nomusic = !sv.nomusic; sv_dirty = 1; }
        if (in->down & K_A) start_play();
        if (in->down & K_B) { ai_begin(); break; }
        if (in->down & K_START) return 1;
        break;
    }
    case ST_SRVLOAD:
        if (stime > 30) { errmsg[0] = 0; build_groups(); srvsel = 0; srvtop = 0;
            if (sv.srvMode == 1) for (int k = 0; k < ngrp; k++) if (grp[k].clu == sv.srvClu) srvsel = k + 1;
            if (sv.srvMode == 2) srvsel = sv.customSid ? ngrp + 2 : ngrp + 1;
            set_state(ST_SERVERS); }
        break;
    case ST_SERVERS: {
        int rows = ngrp + 3;   // auto, groups..., custom ip, server number
        if (in->down & K_DUP) srvsel = (srvsel + rows - 1) % rows;
        if (in->down & K_DDOWN) srvsel = (srvsel + 1) % rows;
        int act = (in->down & K_A) ? srvsel : -1;
        if (tap) {
            for (int r = 0; r < 5; r++) if (hit(in->tx, in->ty, 8, 36 + r * 32, 290, 30) && srvtop + r < rows) { if (srvsel == srvtop + r) act = srvsel; srvsel = srvtop + r; }
            if (hit(in->tx, in->ty, 302, 36, 16, 78)) srvsel = srvsel > 0 ? srvsel - 1 : 0;
            if (hit(in->tx, in->ty, 302, 118, 16, 78)) srvsel = srvsel < rows - 1 ? srvsel + 1 : rows - 1;
            if (hit(in->tx, in->ty, 8, 204, 148, 32)) { set_state(ST_TITLE); break; }
            if (hit(in->tx, in->ty, 164, 204, 148, 32)) { set_state(ST_SRVLOAD); break; }
        }
        if (srvsel < srvtop) srvtop = srvsel;
        if (srvsel > srvtop + 4) srvtop = srvsel - 4;
        if (in->down & K_X) { set_state(ST_SRVLOAD); break; }
        if (act == ngrp + 2) {   // join a server by its number (the one the slither.io app shows)
            char b[25] = "";
            if (plat_keyboard(b, 6, "server number (like 8070)")) {
                int want = atoi(b), found = -1;
                for (int i = 0; i < nsrv; i++) if (srv[i].sid == want && want > 0) { found = i; break; }
                if (found >= 0) {
                    snprintf(sv.custom, sizeof sv.custom, "%s:%d", srv[found].ip, srv[found].port);
                    sv.customSid = (uint16_t)want; sv.srvMode = 2; sv_dirty = 1; set_state(ST_TITLE);
                } else snprintf(errmsg, sizeof errmsg, "Server #%d isn't in the server list right now. It may be full, closed, or for a different version of the game.", want);
            }
            act = -1;
        }
        if (act == 0) { sv.srvMode = 0; sv_dirty = 1; set_state(ST_TITLE); }
        else if (act > 0 && act <= ngrp) { sv.srvMode = 1; sv.srvClu = (int16_t)grp[act - 1].clu; sv_dirty = 1; set_state(ST_TITLE); }
        else if (act == ngrp + 1) {
            char b[25]; snprintf(b, sizeof b, "%s", sv.custom);
            if (plat_keyboard(b, 24, "server ip:port  (like 1.2.3.4:444)")) {
                char *c = strchr(b, ':'); int ok = c && atoi(c + 1) > 0 && atoi(c + 1) < 65536 && c - b >= 7;
                for (char *q = b; ok && q < c; q++) if (!((*q >= '0' && *q <= '9') || *q == '.')) ok = 0;
                if (ok) { snprintf(sv.custom, sizeof sv.custom, "%s", b); sv.customSid = 0; sv.srvMode = 2; sv_dirty = 1; set_state(ST_TITLE); }
                else { snprintf(errmsg, sizeof errmsg, "That doesn't look like ip:port (example 15.204.212.200:444)"); }
            }
        }
        if (in->down & K_B) set_state(ST_TITLE);
        break; }
    case ST_FIND:
        if (stime > 30) {      // let one frame draw "finding a server" first
            pick_server();
            set_state(ST_CONNECT);
        }
        break;
    case ST_CONNECT:
        if (stime > 30) {
            if (ws_open(server_ip, server_port, "/slither", "https://slither.com") < 0) {
                snprintf(errmsg, sizeof errmsg, "%s", ws_error()); set_state(ST_ERR);
            } else set_state(ST_JOIN);
        }
        break;
    case ST_JOIN: case ST_PLAY: case ST_DEAD: {
        if (offline) ai_update(dt);
        else if (ws_state() == WS_HANDSHAKE || ws_state() == WS_OPEN) ws_poll(on_ws, NULL);
        if (state == ST_ERR) break;
        int ws = ws_state();
        if (!offline && (ws == WS_ERROR || ws == WS_CLOSED) && state != ST_DEAD) {
            snprintf(errmsg, sizeof errmsg, "%s", ws_error()[0] ? ws_error() : "Disconnected.");
            if (state == ST_JOIN) strncat(errmsg, " The server may be full - try again.", sizeof errmsg - strlen(errmsg) - 1);
            set_state(ST_ERR); break;
        }
        if (!offline && state == ST_JOIN && stime > 12000) { ws_close(); snprintf(errmsg, sizeof errmsg, "The server didn't let us in. slither.io may have changed - try again later."); set_state(ST_ERR); break; }
        if (state == ST_PLAY) {
            // steering
            if (in->cx * in->cx + in->cy * in->cy > 40 * 40) want_ang = atan2f(-in->cy, in->cx);
            if (in->held & K_DLEFT) want_ang -= 0.0032f * dt;
            if (in->held & K_DRIGHT) want_ang += 0.0032f * dt;
            if (in->held & K_DUP) want_ang += angdiff(-PIf / 2 - want_ang) * fminf(1, 0.01f * dt);
            if (in->held & K_DDOWN) want_ang += angdiff(PIf / 2 - want_ang) * fminf(1, 0.01f * dt);
            want_ang = wrapang(want_ang);
            boosting = (in->held & (K_A | K_B | K_R | K_ZR | K_ZL)) != 0;
            if (in->touching) {
                int dx = in->tx - 160, dy = in->ty - 120;
                if (dx * dx + dy * dy > 12 * 12) want_ang = wrapang(atan2f(dy, dx));
                if (dx * dx + dy * dy > 100 * 100) boosting = 1;
            }
            if (in->down & K_X) { user_zoom = fminf(2.0f, user_zoom + 0.1f); sv.zoom = (uint8_t)(user_zoom * 10 + .5f); sv_dirty = 1; }
            if (in->down & K_Y) { user_zoom = fmaxf(0.6f, user_zoom - 0.1f); sv.zoom = (uint8_t)(user_zoom * 10 + .5f); sv_dirty = 1; }
            send_input();
            if (in->down & K_START) { ws_close(); ai_stop(); reset_world(); set_state(ST_TITLE); break; }
        }
        sim_step(dt);
        if (state == ST_DEAD) {
            if (stime > 1500 && ws_state() != WS_IDLE) ws_close();
            if (in->down & K_A || (tap && hit(in->tx, in->ty, 60, 100, 200, 40))) { ws_close(); if (offline) { my_id = -1; kills = 0; set_state(ST_JOIN); ai_spawn_me(); } else start_play(); }
            else if (!offline && (in->down & K_X || (tap && hit(in->tx, in->ty, 60, 148, 200, 36)))) {   // keep playing on this exact server
                snprintf(sv.custom, sizeof sv.custom, "%s:%d", server_ip, server_port); sv.customSid = (uint16_t)real_sid; sv.srvMode = 2; sv_dirty = 1; stayed = 1;
            }
            else if (in->down & (K_B | K_START) || (tap && hit(in->tx, in->ty, 60, 192, 200, 36))) { ws_close(); ai_stop(); reset_world(); set_state(ST_TITLE); }
        }
        break;
    }
    case ST_ERR:
        if (in->down & K_A || (tap && hit(in->tx, in->ty, 60, 150, 200, 44))) start_play();
        else if (in->down & (K_B | K_START) || (tap && hit(in->tx, in->ty, 60, 200, 200, 34))) { reset_world(); set_state(ST_TITLE); }
        break;
    }
    return 0;
}

static void hud_top(uint16_t *fb) {
    Snake *o = me();
    char b[96];
    int len = o ? score_of(o->sct, o->fam) : final_len;
    snprintf(b, sizeof b, "Your length: %d", len);
    textsh(fb, 400, &F_SMALL, 6, 206, b, 0xFFFF);
    if (rank > 0) { snprintf(b, sizeof b, "Your rank: %d of %d", rank, slither_count); textsh(fb, 400, &F_SMALL, 6, 222, b, RGB(190, 190, 190)); }
    if (lagging) textsh(fb, 400, &F_SMALL, 330, 4, "lagging...", RGB(255, 120, 120));
}

void game_draw_top(uint16_t *fb) {
    switch (state) {
    case ST_TITLE:
        blit_art(fb);
        textc(fb, 400, &F_SMALL, 200, 222, "A: play online      B: play against A.I.", 0xFFFF);
        text(fb, 400, &F_SMALL, 4, 4, VERSION_STR, RGB(200, 200, 230));
        text(fb, 400, &F_SMALL, 396 - textw(&F_SMALL, "unofficial - not made by slither.io"), 4, "unofficial - not made by slither.io", RGB(200, 200, 230));
        break;
    case ST_SRVLOAD: case ST_SERVERS: {
        blit_art(fb);
        panel(fb, 400, 20, 150, 360, 80, 0, 180, 12);
        if (state == ST_SRVLOAD) { textc(fb, 400, &F_MENU, 200, 172, "Checking servers...", 0xFFFF); break; }
        char b[96];
        if (srvsel == 0) { textsh(fb, 400, &F_MENU, 34, 156, "Auto", 0xFFFF); textwrap(fb, 400, &F_SMALL, 34, 184, 330, "Picks the server group with the lowest ping every time you play.", RGB(210, 210, 220), 0); }
        else if (srvsel <= ngrp) {
            Group *g = &grp[srvsel - 1];
            snprintf(b, sizeof b, "Server group %d", g->clu); textsh(fb, 400, &F_MENU, 34, 156, b, 0xFFFF);
            if (g->ping >= 0) snprintf(b, sizeof b, "ping %d ms   -   %d players on %d servers", g->ping, g->players, g->servers);
            else snprintf(b, sizeof b, "no answer   -   %d players on %d servers", g->players, g->servers);
            textsh(fb, 400, &F_SMALL, 34, 186, b, RGB(210, 210, 220));
            textsh(fb, 400, &F_SMALL, 34, 204, g->ping < 0 ? "might be blocked or far away" : g->ping < 80 ? "close to you - smooth" : g->ping < 160 ? "okay - a little lag" : "far away - expect lag", g->ping < 0 ? RGB(255, 130, 130) : g->ping < 80 ? RGB(130, 255, 150) : g->ping < 160 ? RGB(255, 220, 110) : RGB(255, 140, 110));
        } else if (srvsel == ngrp + 2) {
            textsh(fb, 400, &F_MENU, 34, 156, "Join server by number", 0xFFFF);
            textwrap(fb, 400, &F_SMALL, 34, 184, 330, errmsg[0] ? errmsg : "Type the server number your friend sees (like 8070) to play on the same server.", errmsg[0] ? RGB(255, 140, 140) : RGB(210, 210, 220), 0);
        } else {
            textsh(fb, 400, &F_MENU, 34, 156, "Custom server", 0xFFFF);
            textwrap(fb, 400, &F_SMALL, 34, 184, 330, errmsg[0] && state == ST_SERVERS ? errmsg : "Type a server address like 15.204.212.200:444", errmsg[0] ? RGB(255, 140, 140) : RGB(210, 210, 220), 0);
        }
        break;
    }
    case ST_FIND: case ST_CONNECT: case ST_JOIN: {
        blit_art(fb);
        panel(fb, 400, 60, 180, 280, 44, 0, 170, 12);
        const char *m = state == ST_FIND ? "Finding the closest server..." : state == ST_CONNECT ? "Connecting..." : "Joining the game...";
        textc(fb, 400, &F_MENU, 200, 186, m, 0xFFFF);
        int dots = (int)(stime / 250) % 4;
        for (int i = 0; i < 3; i++) disc(fb, 400, 186 + i * 14, 216, 3, i < dots ? 0xFFFF : RGB(90, 90, 90), 256);
        break;
    }
    case ST_PLAY: case ST_DEAD:
        draw_world(fb);
        hud_top(fb);
        if (state == ST_DEAD) {
            panel(fb, 400, 70, 80, 260, 70, 0, 160, 14);
            char b[64]; snprintf(b, sizeof b, "Your final length was %d", final_len);
            textc(fb, 400, &F_MENU, 200, 90, b, 0xFFFF);
            snprintf(b, sizeof b, "Kills: %d     Best this session: %d", kills, best_len);
            textc(fb, 400, &F_SMALL, 200, 122, b, RGB(200, 200, 200));
        }
        break;
    case ST_ERR:
        blit_art(fb);
        panel(fb, 400, 30, 150, 340, 80, 0, 190, 12);
        textc(fb, 400, &F_MENU, 200, 154, "Couldn't play", RGB(255, 140, 140));
        textwrap(fb, 400, &F_SMALL, 200, 184, 320, errmsg, 0xFFFF, 1);
        break;
    }
}

static void draw_minimap(uint16_t *fb, int cx, int cy, int r) {
    for (int x = -r; x <= r; x++) for (int y = -r; y <= r; y++) {
        int d2 = x * x + y * y;
        if (d2 > r * r) continue;
        uint16_t *p = &PX(fb, cx + x, cy + y);
        *p = d2 > (r - 2) * (r - 2) ? RGB(120, 120, 140) : mix565(*p, RGB(0, 0, 0), 170);
    }
    // like the official client: the map data and your dot both cover the playable circle (the
    // shrinking border), drawn a little inside the ring
    float rr = (r - 2) * 0.9f;
    if (mm_have && mmsz > 0) {
        float cell = 2 * rr / mmsz; int bs = (int)ceilf(cell); if (bs < 1) bs = 1;
        for (int yy = 0; yy < mmsz; yy++) for (int xx = 0; xx < mmsz; xx++) if (mm[yy * MMS + xx]) {
            int px0 = (int)(cx - rr + xx * cell), py0 = (int)(cy - rr + yy * cell);
            for (int a = 0; a < bs; a++) for (int b = 0; b < bs; b++) {
                int qx = px0 + a, qy = py0 + b, dx = qx - cx, dy = qy - cy;
                if (dx * dx + dy * dy <= (r - 3) * (r - 3)) pblend(fb, 320, qx, qy, RGB(160, 160, 160), 190);
            }
        }
    }
    Snake *o = me();
    float mx = view_x, my = view_y;
    if (o) { mx = o->x; my = o->y; }
    float fr = flux_grd > 100 ? flux_grd : (float)grd;
    float u = (mx - grd) / fr, v = (my - grd) / fr, ul = sqrtf(u * u + v * v);
    if (ul > 1.05f) { u *= 1.05f / ul; v *= 1.05f / ul; }
    disc(fb, 320, cx + u * rr, cy + v * rr, 3.2f, RGB(255, 140, 140), 256);
    disc(fb, 320, cx + u * rr, cy + v * rr, 1.6f, 0xFFFF, 256);
}

void game_draw_bottom(uint16_t *fb) {
    bg_bottom(fb);
    switch (state) {
    case ST_TITLE: {
        panel(fb, 320, 30, 8, 260, 32, RGB(250, 250, 250), 240, 16);
        const char *nk = sv.nick[0] ? sv.nick : "tap to type a nickname";
        int w = textw(&F_MENU, nk);
        text(fb, 320, &F_MENU, 160 - w / 2, 10, nk, sv.nick[0] ? RGB(30, 30, 40) : RGB(140, 140, 150));
        draw_skin_preview(fb, 160, 69, sv.skin, (float)skin_prev_anim);
        panel(fb, 320, 6, 49, 36, 40, 0, 140, 10); textc(fb, 320, &F_BIG, 24, 53, "<", 0xFFFF);
        panel(fb, 320, 278, 49, 36, 40, 0, 140, 10); textc(fb, 320, &F_BIG, 296, 53, ">", 0xFFFF);
        img_button(fb, 6, 104, BTN_ONLINE_W, BTN_ONLINE_H, BTN_ONLINE_C, BTN_ONLINE_A);
        img_button(fb, 162, 104, BTN_AI_W, BTN_AI_H, BTN_AI_C, BTN_AI_A);
        { char sb[64]; panel(fb, 320, 50, 196, 220, 22, RGB(40, 60, 120), 220, 11); textc(fb, 320, &F_SMALL, 160, 200, srv_label(sb, sizeof sb), 0xFFFF); }
        textc(fb, 320, &F_SMALL, 160, 224, sv.nomusic ? "L/R skin  Y name  X server  SELECT music on" : "L/R skin  Y name  X server  SELECT music off", RGB(190, 190, 205));
        break;
    }
    case ST_SRVLOAD: case ST_SERVERS: {
        textc(fb, 320, &F_SMALL, 160, 12, "Pick a server", RGB(220, 220, 235));
        if (state == ST_SRVLOAD) { textc(fb, 320, &F_MENU, 160, 100, "Loading...", 0xFFFF); break; }
        int rows = ngrp + 3; char b[64];
        for (int r = 0; r < 5 && srvtop + r < rows; r++) {
            int i = srvtop + r, y = 36 + r * 32, on = i == srvsel;
            int chosen = (i == 0 && sv.srvMode == 0) || (i > 0 && i <= ngrp && sv.srvMode == 1 && grp[i - 1].clu == sv.srvClu) || (i == ngrp + 1 && sv.srvMode == 2 && !sv.customSid) || (i == ngrp + 2 && sv.srvMode == 2 && sv.customSid);
            panel(fb, 320, 8, y, 290, 30, on ? RGB(255, 255, 255) : 0, on ? 60 : 150, 8);
            if (i == 0) snprintf(b, sizeof b, "Auto (closest)");
            else if (i <= ngrp) snprintf(b, sizeof b, "Group %d", grp[i - 1].clu);
            else if (i == ngrp + 1) snprintf(b, sizeof b, sv.custom[0] && !sv.customSid ? "Custom: %.15s" : "Custom IP...", sv.custom);
            else if (sv.customSid) snprintf(b, sizeof b, "Server number: #%d", sv.customSid);
            else snprintf(b, sizeof b, "Join server by number...");
            text(fb, 320, &F_MENU, 18, y + 4, b, 0xFFFF);
            if (i > 0 && i <= ngrp) {
                Group *g = &grp[i - 1]; uint16_t pc = g->ping < 0 ? RGB(255, 120, 120) : g->ping < 80 ? RGB(120, 255, 140) : g->ping < 160 ? RGB(255, 220, 100) : RGB(255, 140, 100);
                if (g->ping >= 0) snprintf(b, sizeof b, "%d ms", g->ping); else snprintf(b, sizeof b, "--");
                text(fb, 320, &F_SMALL, 176, y + 9, b, pc);
                snprintf(b, sizeof b, "%d", g->players); text(fb, 320, &F_SMALL, 286 - textw(&F_SMALL, b), y + 9, b, RGB(200, 200, 210));
            }
            if (chosen) disc(fb, 320, 290, y + 15, 3, RGB(120, 255, 140), 256);
        }
        if (rows > 5) { int th = 158 * 5 / rows, ty = 36 + (158 - th) * srvtop / (rows - 5); panel(fb, 320, 302, 36, 14, 158, 0, 120, 6); panel(fb, 320, 303, ty, 12, th, RGB(220, 220, 220), 200, 5); }
        if (!ngrp) textc(fb, 320, &F_SMALL, 160, 120, "Couldn't load the server list - Auto will use a backup server.", RGB(255, 160, 160));
        button(fb, 8, 204, 148, 32, "Back (B)", 0, RGB(90, 90, 120));
        button(fb, 164, 204, 148, 32, "Refresh (X)", 0, RGB(40, 110, 180));
        break;
    }
    case ST_FIND: case ST_CONNECT: case ST_JOIN: {
        textc(fb, 320, &F_MENU, 160, 70, "Please wait", 0xFFFF);
        char b[80];
        if (server_ip[0] && state != ST_FIND) { snprintf(b, sizeof b, "Server %s:%d", server_ip, server_port); textc(fb, 320, &F_SMALL, 160, 110, b, RGB(190, 190, 200)); }
        textc(fb, 320, &F_SMALL, 160, 200, "Make sure your 3DS is online.", RGB(170, 170, 185));
        break;
    }
    case ST_PLAY: case ST_DEAD: {
        // leaderboard
        panel(fb, 320, 4, 4, 178, 196, 0, 150, 10);
        textsh(fb, 320, &F_SMALL, 12, 8, "Leaderboard", 0xFFFF);
        for (int i = 0; i < nlb; i++) {
            char b[48]; int y = 26 + i * 17;
            uint16_t c = lb_pos == i + 1 ? RGB(255, 255, 255) : RGB(COLR[lb[i].cv][0], COLR[lb[i].cv][1], COLR[lb[i].cv][2]);
            snprintf(b, sizeof b, "#%d", i + 1); text(fb, 320, &F_SMALL, 10, y, b, mix565(c, 0, 60));
            char nk[16]; strncpy(nk, lb[i].nk[0] ? lb[i].nk : "~", 15); nk[15] = 0;
            text(fb, 320, &F_SMALL, 38, y, nk, c);
            snprintf(b, sizeof b, "%d", lb[i].score); text(fb, 320, &F_SMALL, 176 - textw(&F_SMALL, b), y, b, c);
        }
        draw_minimap(fb, 252, 66, 58);
        char b[64];
        snprintf(b, sizeof b, "Kills: %d", kills); textsh(fb, 320, &F_SMALL, 200, 132, b, 0xFFFF);
        if (offline) {
            textsh(fb, 320, &F_SMALL, 200, 166, "Vs A.I.", RGB(210, 170, 255));
            textsh(fb, 320, &F_SMALL, 200, 180, "offline", RGB(170, 170, 185));
        } else {
            if (real_sid) snprintf(b, sizeof b, "Server #%d", real_sid); else snprintf(b, sizeof b, "Server:");
            textsh(fb, 320, &F_SMALL, 200, 166, b, real_sid ? RGB(255, 230, 120) : RGB(170, 170, 185));
            snprintf(b, sizeof b, "%s:%d", server_ip, server_port); textsh(fb, 320, &F_SMALL, 200, 180, b, RGB(190, 190, 205));
        }
        if (ping_ms > 0) { snprintf(b, sizeof b, "Ping: %d ms", (int)ping_ms); textsh(fb, 320, &F_SMALL, 200, 148, b, RGB(190, 190, 190)); }
        if (state == ST_PLAY) {
            // steering ring
            for (int k = 0; k < 64; k++) { float an = k * PI2 / 64; pblend(fb, 320, 160 + (int)(cosf(an) * 100), 120 + (int)(sinf(an) * 100), 0xFFFF, 50); }
            textc(fb, 320, &F_SMALL, 160, 206, "Pad/touch: steer   A/B/R: boost", RGB(200, 200, 215));
            textc(fb, 320, &F_SMALL, 160, 222, "X/Y: zoom   START: leave", RGB(160, 160, 180));
        } else {
            panel(fb, 320, 0, 0, 320, 240, 0, 120, 0);
            if (offline) snprintf(b, sizeof b, "Playing against A.I.");
            else if (real_sid) snprintf(b, sizeof b, "Server #%d  (%s:%d)", real_sid, server_ip, server_port); else snprintf(b, sizeof b, "Server %s:%d", server_ip, server_port);
            textc(fb, 320, &F_SMALL, 160, 76, b, RGB(220, 220, 235));
            button(fb, 60, 100, 200, 40, "Play again (A)", 0, RGB(60, 175, 80));
            if (!offline) button(fb, 60, 148, 200, 36, stayed ? "Saved! Staying here" : "Stay on this server (X)", 0, stayed ? RGB(40, 150, 90) : RGB(40, 110, 180));
            button(fb, 60, 192, 200, 36, "Menu (B)", 0, RGB(90, 90, 120));
        }
        break;
    }
    case ST_ERR:
        textc(fb, 320, &F_MENU, 160, 60, "Something went wrong", 0xFFFF);
        button(fb, 60, 150, 200, 44, "Try again (A)", 0, RGB(60, 175, 80));
        button(fb, 60, 200, 200, 34, "Menu (B)", 0, RGB(90, 90, 120));
        break;
    }
}

int game_save_blob(const void **data, int *len) {
    if (!sv_dirty) return 0;
    sv_dirty = 0; *data = &sv; *len = sizeof sv; return 1;
}
void game_shutdown(void) { ws_close(); ai_stop(); reset_world(); free(bg_e); bg_e = NULL; bg_cap = 0; }
