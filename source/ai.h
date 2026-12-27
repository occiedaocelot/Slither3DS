/* ================================================================ offline: play against A.I.
   A small slither.io server that runs on the 3DS itself. It talks to the rest of the game with the
   same packets the real servers send, so the snakes look and move exactly like they do online.
   Included from slither.c (after got_packet). */

#define AI_G     6000              // world is a circle around (AI_G, AI_G)
#define AI_FLUX  5880              // its edge
#define AI_MSL   42                // distance between body points
#define AI_STEP  16.0f             // ms per server step
#define AI_MAXS  40                // snakes (you + bots)
#define AI_MAXF  5500              // food
#define AI_MAXP  1500              // body points per snake
#define AI_FOOD  3800              // natural food kept in the world
#define AI_FC    480               // food grid cell (= one food sector)
#define AI_FGW   30                // food grid width (30*480 = 14400 > 2*AI_G)
#define AI_BC    160               // body grid cell
#define AI_BGW   90                // body grid width

typedef struct { float x, y; } AP;
typedef struct {
    int alive, bot, id;
    float x, y, ang, wang, sp, fam;
    int sct; AP *p;                 // body points, oldest first; number of points == sct
    int boost; float boostAcc;
    char nk[25]; int cv;
    int lab, lwb, lsb, ldir, lastE; // last 'e' packet sent
    int aggr; float think, tx, ty, wanderT, huntT, coolT; int target;
    float respawn;
} AS;
static AS as[AI_MAXS]; static int nas;   // as[0] is you
static int ai_steps, ai_nextid;
static float ai_acc, ai_lbT, ai_mmT;
typedef struct { float x, y; int id; uint8_t sx, sy, rx, ry, cv, rb, nat, gone; } AF;
static AF af[AI_MAXF]; static int naf, ai_natural;
static int fg_head[AI_FGW * AI_FGW], fg_next[AI_MAXF], fg_sum[AI_FGW * AI_FGW];
#define FH 16384
static int fh[FH], fh_used;   // food ids (0 = empty, -1 = removed), so adding food doesn't search the whole list
static int fh_has(int id) { for (int h = (id * 2654435761u) >> 18 & (FH - 1);; h = (h + 1) & (FH - 1)) { if (!fh[h]) return 0; if (fh[h] == id) return 1; } }
static void fh_put(int id) { int h = (id * 2654435761u) >> 18 & (FH - 1); while (fh[h] > 0) h = (h + 1) & (FH - 1); if (!fh[h]) fh_used++; fh[h] = id; }
static void fh_del(int id) { for (int h = (id * 2654435761u) >> 18 & (FH - 1); fh[h]; h = (h + 1) & (FH - 1)) if (fh[h] == id) { fh[h] = -1; return; } }
typedef struct { int16_t s, j; } BE;     // body grid entry: snake, point (-1 = head)
static BE *bg_e; static int bg_cap, bg_n;
static int bg_start[AI_BGW * AI_BGW + 1], bg_cnt[AI_BGW * AI_BGW];

typedef struct { int nbots, maxStart, thinkMs; float look, ignore, noise, aggr; const char *name; } AIDiff;
static const AIDiff AID[3] = {
    { 14,  40, 260, 0.55f, 0.30f, 0.60f, 0.00f, "Easy" },
    { 22,  90, 130, 1.00f, 0.05f, 0.15f, 0.30f, "Normal" },
    { 30, 160,  60, 1.35f, 0.00f, 0.00f, 0.70f, "Hard" },
};
static const char *AI_NAMES[] = {
    "Mega Worm", "Danger Noodle", "hungry", "noodle", "speedy", "blue boi", "Pro Gamer", "snek", "Slinky", "wormy",
    "NoodleKing", "zigzag", "Sir Slithers", "the void", "nom nom", "sneaky", "Spaghetti", "Lil Noodle", "Wiggles",
    "Python", "Cobra", "Viper", "Mamba", "ssssss", "lol", "team?", "Long Boi", "Rainbow", "Circle Me", "dont eat me",
    "Zoomer", "Snack Time", "Mr Snake", "Twisty", "Boop", "Gobbler", "Ninja", "Sparkle", "Glow Worm", "Captain Coil", "", "",
};
#define AI_NNAMES ((int)(sizeof AI_NAMES / sizeof AI_NAMES[0]))

static float frand(void) { return (rand() & 32767) / 32767.0f; }
static float ai_sc(int sct) { return fminf(6, 1 + (sct - 2) / 106.0f); }
static int ai_score(AS *s) { return score_of(s->sct, s->fam); }

/* ---------------- packets */
static uint8_t aib[16384 + 64];
static void ai_emit(int len) { memset(aib + len, 0, 64); got_packet(aib, len); }
static int pu16(int m, int v) { aib[m] = v >> 8 & 255; aib[m + 1] = v & 255; return m + 2; }
static int pu24(int m, int v) { if (v < 0) v = 0; if (v > 16777215) v = 16777215; aib[m] = v >> 16 & 255; aib[m + 1] = v >> 8 & 255; aib[m + 2] = v & 255; return m + 3; }
static int famb(float f) { if (f < 0) f = 0; if (f > 0.9999f) f = 0.9999f; return (int)(f * 16777215); }

static void ai_send_snake(AS *s) {
    int m = 0; aib[m++] = 's'; m = pu16(m, s->id);
    m = pu24(m, (int)(s->ang / PI2 * 16777215)); aib[m++] = 0;
    m = pu24(m, (int)(s->wang / PI2 * 16777215));
    m = pu16(m, (int)(s->sp * 1000)); m = pu24(m, famb(s->fam));
    aib[m++] = (uint8_t)s->cv;
    m = pu24(m, (int)(s->x * 5)); m = pu24(m, (int)(s->y * 5));
    int nl = (int)strlen(s->nk); aib[m++] = (uint8_t)nl; memcpy(aib + m, s->nk, nl); m += nl;
    aib[m++] = 0;   // no custom skin data
    aib[m++] = 0;   // accessory
    int np = s->sct;
    int ax = (int)(s->p[0].x * 5), ay = (int)(s->p[0].y * 5);
    m = pu24(m, ax); m = pu24(m, ay);
    float dx = ax / 5.0f, dy = ay / 5.0f;
    for (int j = 1; j < np - 1; j++) {   // relative steps (half units)
        int bx = clampi((int)lroundf((s->p[j].x - dx) * 2) + 127, 0, 255), by = clampi((int)lroundf((s->p[j].y - dy) * 2) + 127, 0, 255);
        aib[m++] = (uint8_t)bx; aib[m++] = (uint8_t)by; dx += (bx - 127) / 2.0f; dy += (by - 127) / 2.0f;
    }
    float ia = wrapang(atan2f(s->p[np - 1].y - s->p[np - 2].y, s->p[np - 1].x - s->p[np - 2].x));   // last point: by angle
    m = pu16(m, (int)(ia / PI2 * 65536) & 65535);
    ai_emit(m);
    s->lab = s->lwb = s->lsb = s->ldir = -1; s->lastE = ai_steps - 100;   // new snake: send its turns right away
}
static void ai_send_e(AS *s, int force) {
    int ab = (int)(s->ang / PI2 * 256) & 255, wb = (int)(s->wang / PI2 * 256) & 255, sb = clampi((int)(s->sp * 18), 0, 255);
    int dir = angdiff(s->wang - s->ang) < 0 ? 1 : 2;
    if (ab == wb) dir = s->ldir;
    if (!force && ab == s->lab && wb == s->lwb && sb == s->lsb && dir == s->ldir) return;
    if (!force && ai_steps - s->lastE < 2) return;
    int m = 0; aib[m++] = dir == 1 ? 'e' : '4'; m = pu16(m, s->id);
    aib[m++] = (uint8_t)ab; aib[m++] = (uint8_t)wb; aib[m++] = (uint8_t)sb;
    ai_emit(m);
    s->lab = ab; s->lwb = wb; s->lsb = sb; s->ldir = dir; s->lastE = ai_steps;
}

/* ---------------- food */
static int ai_food_add(float x, float y, int rb, int cv, int nat) {
    if (naf >= AI_MAXF || x < 1 || y < 1) return -1;
    int sx = (int)(x / AI_FC), sy = (int)(y / AI_FC);
    if (sx > 254 || sy > 254) return -1;
    int rx = clampi((int)((x - sx * AI_FC) / ssd256), 0, 255), ry = clampi((int)((y - sy * AI_FC) / ssd256), 0, 255);
    int id = 0, tries;
    for (tries = 0; tries < 6; tries++) {
        id = sx << 24 | sy << 16 | rx << 8 | ry;
        if (!fh_has(id)) break;
        rx = (rx + 3) & 255; ry = (ry + 5) & 255;
    }
    if (tries == 6) return -1;
    AF *f = &af[naf++];
    f->sx = sx; f->sy = sy; f->rx = rx; f->ry = ry; f->id = id; f->cv = (uint8_t)(cv % NCOL); f->rb = (uint8_t)clampi(rb, 10, 255);
    f->x = sx * AI_FC + rx * ssd256; f->y = sy * AI_FC + ry * ssd256; f->nat = (uint8_t)nat; f->gone = 0;
    if (nat) ai_natural++;
    fh_put(id);
    int m = 0; aib[m++] = 'b'; aib[m++] = f->sx; aib[m++] = f->sy; aib[m++] = f->rx; aib[m++] = f->ry; aib[m++] = f->cv; aib[m++] = f->rb;
    ai_emit(m);
    return naf - 1;
}
static void ai_food_random(void) {
    float r = sqrtf(frand()) * (AI_FLUX - 120), a = frand() * PI2;
    ai_food_add(AI_G + cosf(a) * r, AI_G + sinf(a) * r, 20 + rand() % 40, rand() % 9, 1);
}
static void ai_food_grid(void) {
    for (int i = 0; i < AI_FGW * AI_FGW; i++) { fg_head[i] = -1; fg_sum[i] = 0; }
    for (int i = 0; i < naf; i++) {
        int gx = clampi((int)(af[i].x / AI_FC), 0, AI_FGW - 1), gy = clampi((int)(af[i].y / AI_FC), 0, AI_FGW - 1);
        fg_next[i] = fg_head[gy * AI_FGW + gx]; fg_head[gy * AI_FGW + gx] = i; fg_sum[gy * AI_FGW + gx] += af[i].rb;
    }
}
static void ai_food_compact(void) {
    int k = 0;
    for (int i = 0; i < naf; i++) if (!af[i].gone) k++; else if (af[i].nat) ai_natural--;
    if (k != naf) {
        for (int i = 0; i < naf; i++) if (af[i].gone) fh_del(af[i].id);
        k = 0; for (int i = 0; i < naf; i++) if (!af[i].gone) af[k++] = af[i];
        naf = k;
        if (fh_used > FH * 3 / 4) { memset(fh, 0, sizeof fh); fh_used = 0; for (int i = 0; i < naf; i++) fh_put(af[i].id); }   // clear out removed slots
    }
}
static int skin_color(int cv) { int n = SKINS[cv][0]; return n > 0 ? SKINS[cv][1 + rand() % (n < 39 ? n : 39)] % NCOL : 0; }

/* ---------------- body grid (for collisions and the bots' eyes) */
static void ai_body_grid(void) {
    int tot = 0;
    for (int i = 0; i < nas; i++) if (as[i].alive) tot += as[i].sct + 1;
    if (tot > bg_cap) { bg_cap = tot + 1024; bg_e = realloc(bg_e, bg_cap * sizeof(BE)); }
    memset(bg_cnt, 0, sizeof bg_cnt);
    #define BCELL(px, py) (clampi((int)((py) / AI_BC), 0, AI_BGW - 1) * AI_BGW + clampi((int)((px) / AI_BC), 0, AI_BGW - 1))
    for (int i = 0; i < nas; i++) if (as[i].alive) {
        for (int j = 0; j < as[i].sct; j++) bg_cnt[BCELL(as[i].p[j].x, as[i].p[j].y)]++;
        bg_cnt[BCELL(as[i].x, as[i].y)]++;
    }
    bg_start[0] = 0;
    for (int c = 0; c < AI_BGW * AI_BGW; c++) { bg_start[c + 1] = bg_start[c] + bg_cnt[c]; bg_cnt[c] = bg_start[c]; }
    for (int i = 0; i < nas; i++) if (as[i].alive) {
        for (int j = 0; j < as[i].sct; j++) { int c = BCELL(as[i].p[j].x, as[i].p[j].y); bg_e[bg_cnt[c]++] = (BE){ (int16_t)i, (int16_t)j }; }
        int c = BCELL(as[i].x, as[i].y); bg_e[bg_cnt[c]++] = (BE){ (int16_t)i, -1 };
    }
    bg_n = tot;
}
static float seg_d2(float px, float py, float ax, float ay, float bx, float by) {
    float vx = bx - ax, vy = by - ay, wx = px - ax, wy = py - ay, L = vx * vx + vy * vy;
    float t = L > 0 ? (wx * vx + wy * vy) / L : 0; if (t < 0) t = 0; if (t > 1) t = 1;
    float dx = wx - vx * t, dy = wy - vy * t; return dx * dx + dy * dy;
}
// does snake si's head hit another snake? returns the other snake's index or -1
static int ai_hit(int si) {
    AS *s = &as[si]; float rh = 14.5f * ai_sc(s->sct);
    int cx = (int)(s->x / AI_BC), cy = (int)(s->y / AI_BC);
    for (int gy = cy - 1; gy <= cy + 1; gy++) for (int gx = cx - 1; gx <= cx + 1; gx++) {
        if (gx < 0 || gy < 0 || gx >= AI_BGW || gy >= AI_BGW) continue;
        int c = gy * AI_BGW + gx;
        for (int k = bg_start[c]; k < bg_start[c + 1]; k++) {
            BE e = bg_e[k]; if (e.s == si || e.j < 0) continue;
            AS *o = &as[e.s]; if (!o->alive) continue;
            float ro = 14.5f * ai_sc(o->sct), lim = ro + rh * 0.5f;
            AP a = o->p[e.j]; float bx, by;
            if (e.j + 1 < o->sct) { bx = o->p[e.j + 1].x; by = o->p[e.j + 1].y; } else { bx = o->x; by = o->y; }
            if (seg_d2(s->x, s->y, a.x, a.y, bx, by) < lim * lim) return e.s;
        }
    }
    return -1;
}
// how far snake si can go in direction ang before hitting something (up to look)
static float ai_probe(int si, float hx, float hy, float ang, float look, float rme) {
    float ca = cosf(ang), sa = sinf(ang);
    for (float d = 24; d <= look; d += 24) {
        float px = hx + ca * d, py = hy + sa * d;
        float ex = px - AI_G, ey = py - AI_G;
        if (ex * ex + ey * ey > (AI_FLUX - rme - 40) * (AI_FLUX - rme - 40)) return d;
        int cx = (int)(px / AI_BC), cy = (int)(py / AI_BC);
        for (int gy = cy - 1; gy <= cy + 1; gy++) for (int gx = cx - 1; gx <= cx + 1; gx++) {
            if (gx < 0 || gy < 0 || gx >= AI_BGW || gy >= AI_BGW) continue;
            int c = gy * AI_BGW + gx;
            for (int k = bg_start[c]; k < bg_start[c + 1]; k++) {
                BE e = bg_e[k]; if (e.s == si) continue;
                AS *o = &as[e.s]; if (!o->alive) continue;
                float qx = e.j < 0 ? o->x : o->p[e.j].x, qy = e.j < 0 ? o->y : o->p[e.j].y;
                float lim = 14.5f * ai_sc(o->sct) + rme + 14;
                if (e.j < 0) lim += 30;   // give heads more room: they move
                float dx = qx - px, dy = qy - py;
                if (dx * dx + dy * dy < lim * lim) return d;
            }
        }
    }
    return look;
}

/* ---------------- snakes */
// distance from (x,y) to the nearest snake body or head
static int ai_room_ok(float x, float y, float room) {   // quick yes/no version (stops at the first thing too close)
    for (int i = 0; i < nas; i++) if (as[i].alive) {
        AS *o = &as[i]; float r = 14.5f * ai_sc(o->sct), lim = room + r, lh = lim + 200;
        float dx = o->x - x, dy = o->y - y; if (dx * dx + dy * dy < lh * lh) return 0;
        for (int j = 0; j < o->sct; j += 2) { dx = o->p[j].x - x; dy = o->p[j].y - y; if (dx * dx + dy * dy < lim * lim) return 0; }
    }
    return 1;
}
static float ai_space(float x, float y) {
    float best = 1e9f;
    for (int i = 0; i < nas; i++) if (as[i].alive) {
        AS *o = &as[i]; float r = 14.5f * ai_sc(o->sct);
        float dx = o->x - x, dy = o->y - y, d = sqrtf(dx * dx + dy * dy) - r - 200;   // heads: extra room, they move
        if (d < best) best = d;
        for (int j = 0; j < o->sct; j += 2) { dx = o->p[j].x - x; dy = o->p[j].y - y; d = sqrtf(dx * dx + dy * dy) - r; if (d < best) best = d; }
    }
    return best;
}
static void ai_make_body(AS *s, float x, float y, float ang, int sct) {
    if (sct < 2) sct = 2;
    if (sct > AI_MAXP) sct = AI_MAXP;
    free(s->p); s->p = malloc(AI_MAXP * sizeof(AP));
    s->sct = sct; s->ang = s->wang = ang;
    // lay the body behind the head, curling so long snakes stay coiled up (and inside the world)
    float bang = ang + PIf, turn = (rand() & 1 ? 1 : -1) * (0.10f + 0.18f * frand());
    float px = roundf(x - cosf(ang) * 2), py = roundf(y - sinf(ang) * 2);
    s->p[sct - 1] = (AP){ px, py };
    for (int j = sct - 2; j >= 0; j--) {
        if (j < sct - 6) bang += turn;
        px = roundf(px + cosf(bang) * AI_MSL); py = roundf(py + sinf(bang) * AI_MSL);
        s->p[j] = (AP){ px, py };
    }
    s->x = x; s->y = y;
}
// a spot with at least `room` of free space (and far from you); returns 0 if there's none right now
static int ai_spawn_spot(float *ox, float *oy, float minR, float maxR, float room) {
    for (int t = 0; t < 60; t++) {
        float r = minR + sqrtf(frand()) * (maxR - minR), a = frand() * PI2;
        float x = AI_G + cosf(a) * r, y = AI_G + sinf(a) * r;
        if (as[0].alive) { float dx = x - as[0].x, dy = y - as[0].y; if (dx * dx + dy * dy < 1000.f * 1000.f) continue; }
        if (ai_room_ok(x, y, room)) { *ox = x; *oy = y; return 1; }
    }
    return 0;
}
static void ai_spawn_bot(AS *s, int first) {
    const AIDiff *D = &AID[2];
    float x, y;
    int sct = 2 + (int)(D->maxStart * powf(frand(), 2.2f));
    float room = 80 + sqrtf((float)sct) * 40;
    if (!ai_spawn_spot(&x, &y, 0, AI_FLUX * (first ? 0.92f : 0.85f) - room, room)) { s->alive = 0; s->respawn = 500; return; }
    float toc = atan2f(AI_G - y, AI_G - x);
    ai_make_body(s, x, y, wrapang(toc + (frand() - 0.5f) * 2.4f), sct);
    s->alive = 1; s->bot = 1; s->id = ai_nextid++;
    s->fam = frand() * 0.9f; s->sp = nsp1 + nsp2 * ai_sc(sct); s->boost = 0; s->boostAcc = 0;
    snprintf(s->nk, sizeof s->nk, "%s", AI_NAMES[rand() % AI_NNAMES]);
    s->cv = rand() % NSKIN;
    s->aggr = frand() < D->aggr; s->think = frand() * D->thinkMs; s->wanderT = 0; s->huntT = 0; s->coolT = 0; s->target = -1;
    s->tx = x; s->ty = y;
    ai_send_snake(s);
}
static int ai_kills_total, ai_edge_total, ai_dbg_killer = -2, ai_dbg_kid;
static void ai_kill(int si, int killer) { ai_kills_total++; if (killer == -1) ai_edge_total++; if (si == 0) { ai_dbg_killer = killer; ai_dbg_kid = killer >= 0 ? as[killer].id : -1; }
    AS *s = &as[si]; if (!s->alive) return;
    float sc = ai_sc(s->sct);
    int step = s->sct > 300 ? 2 : 1;
    for (int j = 0; j < s->sct; j += step) {
        float jx = (frand() - 0.5f) * 20 * sc, jy = (frand() - 0.5f) * 20 * sc;
        ai_food_add(s->p[j].x + jx, s->p[j].y + jy, clampi((int)(45 + sc * 14 + rand() % 30), 30, 200), skin_color(s->cv), 0);
    }
    ai_food_add(s->x, s->y, 90, skin_color(s->cv), 0);
    if (si == 0) { aib[0] = 'v'; aib[1] = 0; ai_emit(2); }
    else { int m = 0; aib[m++] = 's'; m = pu16(m, s->id); aib[m++] = 1; ai_emit(m); }
    if (killer == 0 && si != 0) { aib[0] = 'k'; ai_emit(1); }
    s->alive = 0; s->respawn = 1500 + frand() * 2500;
}

/* ---------------- bot brains */
// is (px,py) unsafe for snake si, which gets there after travelling t units at speed mysp?
static int ai_danger_at(int si, float px, float py, float rme, float t, float mysp) {
    float ex = px - AI_G, ey = py - AI_G, lim = AI_FLUX - rme - 50;
    if (ex * ex + ey * ey > lim * lim) return 1;
    int cx = (int)(px / AI_BC), cy = (int)(py / AI_BC);
    for (int gy = cy - 1; gy <= cy + 1; gy++) for (int gx = cx - 1; gx <= cx + 1; gx++) {
        if (gx < 0 || gy < 0 || gx >= AI_BGW || gy >= AI_BGW) continue;
        int c = gy * AI_BGW + gx;
        for (int k = bg_start[c]; k < bg_start[c + 1]; k++) {
            BE e = bg_e[k]; if (e.s == si) continue;
            AS *o = &as[e.s]; if (!o->alive) continue;
            float ro = 14.5f * ai_sc(o->sct);
            if (e.j < 0) {   // a head: where it will be by the time we get there
                float ahead = fminf(320, t * o->sp / fmaxf(mysp, 1)) + 30;
                float r = ro + rme + 26;
                if (seg_d2(px, py, o->x, o->y, o->x + cosf(o->ang) * ahead, o->y + sinf(o->ang) * ahead) < r * r) return 1;
            } else {
                float r = ro + rme + 12, dx = o->p[e.j].x - px, dy = o->p[e.j].y - py;
                if (dx * dx + dy * dy < r * r) return 1;
            }
        }
    }
    return 0;
}
// follow the curve the snake can really make (turning as hard as it can toward tgt); how far until danger?
static float ai_arc(int si, float tgt, float look) {
    AS *b = &as[si];
    float sc = ai_sc(b->sct), rme = 14.5f * sc, sp = fmaxf(b->sp, 1);
    float scang = .13f + .87f * powf((7 - sc) / 6.0f, 2), spang = fminf(1, sp / spangdv);
    float turnU = 4 * mamu * scang * spang / sp, stp = 18, cap = turnU * stp;
    float x = b->x, y = b->y, a = b->ang;
    for (float d = stp; d <= look; d += stp) {
        float da = angdiff(tgt - a); a += da > cap ? cap : da < -cap ? -cap : da;
        x += cosf(a) * stp; y += sinf(a) * stp;
        if (ai_danger_at(si, x, y, rme, d, sp)) return d;
    }
    return look;
}
// anything at all near this snake? (skip the careful checks out in the open)
static int ai_crowded(int si, float range) {
    AS *b = &as[si];
    float ex = b->x - AI_G, ey = b->y - AI_G, lim = AI_FLUX - range - 60;
    if (ex * ex + ey * ey > lim * lim) return 1;
    int x0 = (int)((b->x - range) / AI_BC), x1 = (int)((b->x + range) / AI_BC), y0 = (int)((b->y - range) / AI_BC), y1 = (int)((b->y + range) / AI_BC);
    for (int gy = y0; gy <= y1; gy++) for (int gx = x0; gx <= x1; gx++) {
        if (gx < 0 || gy < 0 || gx >= AI_BGW || gy >= AI_BGW) continue;
        int c = gy * AI_BGW + gx;
        for (int k = bg_start[c]; k < bg_start[c + 1]; k++) if (bg_e[k].s != si && as[bg_e[k].s].alive) return 1;
    }
    return 0;
}
static void ai_think(int si) {
    AS *b = &as[si];
    float sc = ai_sc(b->sct), sp = fmaxf(b->sp, 1);
    float look = 140 + 70 * sc + sp * 12;
    int score = ai_score(b);
    float gx = b->tx, gy = b->ty; int wantBoost = 0, haveGoal = 0;
    // 1. hunt: get in front of a snake's head so it runs into us
    if (b->aggr && score > 35 && b->coolT <= 0) {
        int best = -1; float bv = 0;
        for (int i = 0; i < nas; i++) if (i != si && as[i].alive) {
            AS *t = &as[i]; float dx = t->x - b->x, dy = t->y - b->y, d = sqrtf(dx * dx + dy * dy);
            if (d > 520 + 40 * sc) continue;
            float v = 1 / (d + 50); if (i == 0) v *= 2.2f;   // you look tasty
            if (ai_score(t) > score * 1.6f) v *= 0.4f;
            if (v > bv) { bv = v; best = i; }
        }
        if (best >= 0) {
            AS *t = &as[best];
            float tdx = cosf(t->ang), tdy = sinf(t->ang), rx = b->x - t->x, ry = b->y - t->y, d = sqrtf(rx * rx + ry * ry);
            float along = rx * tdx + ry * tdy, side = fabsf(rx * -tdy + ry * tdx);
            float mysp = b->boost ? nsp3 : sp, lead = d * (fmaxf(t->sp, 1) / fmaxf(mysp, 1)) + 70 + 25 * ai_sc(t->sct);
            if (along > 20 && side < 90 + 20 * sc) lead = 35;   // already in front: cut straight across its path
            gx = t->x + tdx * lead; gy = t->y + tdy * lead; haveGoal = 1;
            wantBoost = d < 480 && score > 40;
            b->huntT += AID[2].thinkMs;
            if (b->huntT > 5000) { b->huntT = 0; b->coolT = 2500 + frand() * 2500; }
        }
    }
    // 2. big piles of food (a snake just died there): rush over
    if (!haveGoal) {
        int cx = (int)(b->x / AI_FC), cy = (int)(b->y / AI_FC), bc = -1; float bv = 0;
        for (int yy = cy - 2; yy <= cy + 2; yy++) for (int xx = cx - 2; xx <= cx + 2; xx++) {
            if (xx < 0 || yy < 0 || xx >= AI_FGW || yy >= AI_FGW) continue;
            int c = yy * AI_FGW + xx; if (fg_sum[c] < 1400) continue;
            float dx = (xx + .5f) * AI_FC - b->x, dy = (yy + .5f) * AI_FC - b->y, v = fg_sum[c] / (sqrtf(dx * dx + dy * dy) + 200);
            if (v > bv) { bv = v; bc = c; }
        }
        if (bc >= 0) {   // the biggest bite in that pile
            float bb = -1;
            for (int i = fg_head[bc]; i >= 0; i = fg_next[i]) if (!af[i].gone) {
                float dx = af[i].x - b->x, dy = af[i].y - b->y, v = af[i].rb / (sqrtf(dx * dx + dy * dy) + 40);
                if (v > bb) { bb = v; gx = af[i].x; gy = af[i].y; }
            }
            if (bb > 0) { haveGoal = 1; float dx = gx - b->x, dy = gy - b->y; wantBoost = score > 30 && dx * dx + dy * dy < 700 * 700 && dx * dx + dy * dy > 120 * 120; }
        }
    }
    // 3. the best bite nearby, preferring what's ahead (small snakes can't turn around cheaply)
    if (!haveGoal) {
        int cx = (int)(b->x / AI_FC), cy = (int)(b->y / AI_FC), best = -1; float bv = 0;
        for (int yy = cy - 1; yy <= cy + 1; yy++) for (int xx = cx - 1; xx <= cx + 1; xx++) {
            if (xx < 0 || yy < 0 || xx >= AI_FGW || yy >= AI_FGW) continue;
            for (int i = fg_head[yy * AI_FGW + xx]; i >= 0; i = fg_next[i]) {
                if (af[i].gone) continue;
                float dx = af[i].x - b->x, dy = af[i].y - b->y, d = sqrtf(dx * dx + dy * dy);
                float rel = angdiff(atan2f(dy, dx) - b->ang);
                float v = powf(af[i].rb, 1.4f) / ((d + 40) * (1 + (0.6f + 0.15f * sc) * (1 - cosf(rel))));
                if (v > bv) { bv = v; best = i; }
            }
        }
        if (best >= 0) { gx = af[best].x; gy = af[best].y; haveGoal = 1; }
    }
    // 4. wander toward the busy middle
    if (!haveGoal) {
        b->wanderT -= AID[2].thinkMs;
        if (b->wanderT <= 0) {
            float r = sqrtf(frand()) * AI_FLUX * 0.55f, a = frand() * PI2;
            b->tx = AI_G + cosf(a) * r; b->ty = AI_G + sinf(a) * r; b->wanderT = 2500 + frand() * 3000;
        }
        gx = b->tx; gy = b->ty;
    }
    if (b->coolT > 0) b->coolT -= AID[2].thinkMs;
    float gang = wrapang(atan2f(gy - b->y, gx - b->x)), choice = gang;
    // safety: check the real turning curve toward the goal; if it's blocked, find the best way out
    if (ai_crowded(si, look + 160)) {
        float fg = ai_arc(si, gang, look);
        if (fg < look) {
            float bestv = -1e9f, bestf = 0;
            for (int k = -8; k <= 8; k++) {
                float c = wrapang(b->ang + k * (PIf / 8));
                float f = ai_arc(si, c, look);
                float v = f * 4 - fabsf(angdiff(c - gang)) * 25;
                if (f >= look) v += 400;   // fully clear beats everything
                if (v > bestv) { bestv = v; bestf = f; choice = c; }
            }
            if (fg * 4 >= bestv) choice = gang;
            if (bestf < look * 0.8f) wantBoost = 0;   // boosting makes turns wider
        } else if (wantBoost && ai_arc(si, gang, look * 1.6f) < look * 1.6f) wantBoost = 0;
    }
    b->wang = wrapang(choice);
    b->boost = wantBoost;
}

/* ---------------- one server step */
static void ai_step(void) {
    ai_steps++;
    const float vfr = AI_STEP / 8.0f;
    ai_food_grid();
    for (int i = 0; i < nas; i++) {
        AS *s = &as[i]; if (!s->alive) continue;
        float sc = ai_sc(s->sct), scang = .13f + .87f * powf((7 - sc) / 6.0f, 2), spang = fminf(1, s->sp / spangdv);
        float mang = mamu * vfr * scang * spang, d = angdiff(s->wang - s->ang);
        if (fabsf(d) <= mang) s->ang = s->wang; else s->ang = wrapang(s->ang + (d > 0 ? mang : -mang));
        int score = ai_score(s);
        int b = s->boost && score > 20;
        float target = b ? nsp3 : nsp1 + nsp2 * sc;
        s->sp += (target - s->sp) * (target > s->sp ? 0.35f : 0.2f);
        s->x += cosf(s->ang) * s->sp * vfr / 4; s->y += sinf(s->ang) * s->sp * vfr / 4;
        if (b) {   // boosting burns length and leaves a trail of food
            float ds = 0.08f + score * 0.0003f;
            s->boostAcc += ds;
            if (s->boostAcc >= 2.5f) { s->boostAcc -= 2.5f; ai_food_add(s->p[0].x + (frand() - .5f) * 8, s->p[0].y + (frand() - .5f) * 8, 30 + rand() % 20, skin_color(s->cv), 0); }
            s->fam -= ds * fmlts[s->sct < 4095 ? s->sct : 4095] / 15;
            while (s->fam < 0) {
                if (s->sct <= 2) { s->fam = 0; break; }
                memmove(s->p, s->p + 1, (s->sct - 1) * sizeof(AP)); s->sct--; s->fam += 1;
                int m = 0; aib[m++] = 'r'; m = pu16(m, s->id); m = pu24(m, famb(s->fam)); ai_emit(m);
            }
        }
        // new body point every AI_MSL
        AP *L = &s->p[s->sct - 1];
        float dx = s->x - L->x, dy = s->y - L->y, dist = sqrtf(dx * dx + dy * dy);
        while (dist >= AI_MSL) {
            AP np = { roundf(L->x + dx / dist * AI_MSL), roundf(L->y + dy / dist * AI_MSL) };
            int ia = (int)(wrapang(atan2f(np.y - L->y, np.x - L->x)) / PI2 * 65536) & 65535;
            int grow = s->fam >= 1 && s->sct < AI_MAXP;
            int m = 0;
            if (grow) {
                s->fam -= 1; s->p[s->sct++] = np;
                aib[m++] = '+'; m = pu16(m, s->id); m = pu16(m, ia); m = pu16(m, (int)np.x); m = pu16(m, (int)np.y); m = pu24(m, famb(s->fam));
            } else {
                if (s->fam >= 1) s->fam = 0.999f;
                memmove(s->p, s->p + 1, (s->sct - 1) * sizeof(AP)); s->p[s->sct - 1] = np;
                aib[m++] = '='; m = pu16(m, s->id); m = pu16(m, ia); m = pu16(m, (int)np.x); m = pu16(m, (int)np.y);
            }
            ai_emit(m);
            {   // body tightening: exactly what the game does to the drawn snake, so collisions match the screen
                int k = s->sct - 3;
                if (k >= 1) {
                    int lm = k, n = 0; float mv = 0;
                    for (int j = k - 1; j >= 0; j--) {
                        n++; if (n <= 4) mv = cst * n / 4.0f;
                        s->p[j].x += (s->p[lm].x - s->p[j].x) * mv; s->p[j].y += (s->p[lm].y - s->p[j].y) * mv;
                        lm = j;
                    }
                }
            }
            L = &s->p[s->sct - 1]; dx = s->x - L->x; dy = s->y - L->y; dist = sqrtf(dx * dx + dy * dy);
        }
        // eat
        float er = 14.5f * sc + 18 + (b ? 10 : 0);
        int cx = (int)(s->x / AI_FC), cy = (int)(s->y / AI_FC), ate = 0;
        for (int yy = cy - 1; yy <= cy + 1; yy++) for (int xx = cx - 1; xx <= cx + 1; xx++) {
            if (xx < 0 || yy < 0 || xx >= AI_FGW || yy >= AI_FGW) continue;
            for (int k = fg_head[yy * AI_FGW + xx]; k >= 0; k = fg_next[k]) {
                AF *f = &af[k]; if (f->gone) continue;
                float fx = f->x - s->x, fy = f->y - s->y, r = er + f->rb / 10.0f;
                if (fx * fx + fy * fy > r * r) continue;
                f->gone = 1; ate = 1;
                s->fam += (f->rb / 5.0f) * 0.35f * fmlts[s->sct < 4095 ? s->sct : 4095] / 15;
                int m = 0; aib[m++] = '<'; aib[m++] = f->sx; aib[m++] = f->sy; aib[m++] = f->rx; aib[m++] = f->ry; m = pu16(m, s->id); ai_emit(m);
            }
        }
        if (ate) { int m = 0; aib[m++] = 'h'; m = pu16(m, s->id); m = pu24(m, famb(s->fam)); ai_emit(m); }
        ai_send_e(s, 0);
    }
    ai_food_compact();
    // collisions and the world's edge
    ai_body_grid();
    int dead[AI_MAXS], killer[AI_MAXS], nd = 0;
    for (int i = 0; i < nas; i++) if (as[i].alive) {
        float ex = as[i].x - AI_G, ey = as[i].y - AI_G;
        int k = ex * ex + ey * ey > (float)AI_FLUX * AI_FLUX ? -1 : ai_hit(i);   // -1: the edge
        if (k == -1 && ex * ex + ey * ey <= (float)AI_FLUX * AI_FLUX) continue;    // no hit
        dead[nd] = i; killer[nd] = k; nd++;
    }
    for (int i = 0; i < nd; i++) ai_kill(dead[i], killer[i]);
    // bots think, respawn; food grows back
    for (int i = 1; i < nas; i++) {
        AS *s = &as[i];
        if (s->alive) { s->think -= AI_STEP; if (s->think <= 0) { s->think += AID[2].thinkMs; ai_think(i); } }
        else { s->respawn -= AI_STEP; if (s->respawn <= 0) ai_spawn_bot(s, 0); }
    }
    for (int k = 0; k < 3 && ai_natural < AI_FOOD; k++) ai_food_random();
}

static void ai_leaderboard(void) {
    int idx[AI_MAXS], n = 0;
    for (int i = 0; i < nas; i++) if (as[i].alive) idx[n++] = i;
    for (int a = 1; a < n; a++) { int v = idx[a], sc = ai_score(&as[v]), b = a - 1; while (b >= 0 && ai_score(&as[idx[b]]) < sc) { idx[b + 1] = idx[b]; b--; } idx[b + 1] = v; }
    int myrank = 0; for (int i = 0; i < n; i++) if (idx[i] == 0) myrank = i + 1;
    int m = 0; aib[m++] = 'l'; aib[m++] = (uint8_t)(myrank <= 10 ? myrank : 0); m = pu16(m, myrank); m = pu16(m, n);
    for (int i = 0; i < n && i < 10; i++) {
        AS *s = &as[idx[i]];
        m = pu16(m, s->sct); m = pu24(m, famb(s->fam)); aib[m++] = (uint8_t)(s->cv % 9);
        int nl = (int)strlen(s->nk); aib[m++] = (uint8_t)nl; memcpy(aib + m, s->nk, nl); m += nl;
    }
    ai_emit(m);
}
static void ai_minimap(void) {
    enum { MS = 80 };
    static uint8_t cell[MS * MS]; memset(cell, 0, sizeof cell);
    float x0 = AI_G - AI_FLUX, w = 2.0f * AI_FLUX;
    for (int i = 0; i < nas; i++) if (as[i].alive)
        for (int j = 0; j < as[i].sct; j += 2) {
            int cx = (int)((as[i].p[j].x - x0) / w * MS), cy = (int)((as[i].p[j].y - x0) / w * MS);
            if (cx >= 0 && cy >= 0 && cx < MS && cy < MS) cell[cy * MS + cx] = 1;
        }
    int m = 0; aib[m++] = 'M'; m = pu16(m, MS);
    for (int idx = MS * MS - 1; idx >= 0; idx -= 7) {
        int v = 0; for (int i = 0; i < 7; i++) if (idx - i >= 0 && cell[idx - i]) v |= 64 >> i;
        aib[m++] = (uint8_t)v;
    }
    ai_emit(m);
}

/* ---------------- start / input / stop */
static void ai_stop(void) {
    for (int i = 0; i < AI_MAXS; i++) { free(as[i].p); memset(&as[i], 0, sizeof as[i]); }   // start every game clean
    nas = 0; naf = 0; ai_natural = 0; offline = 0; memset(fh, 0, sizeof fh); fh_used = 0; fh_used = 0;
}
static void ai_input(const uint8_t *b, int n) {
    if (n != 1) return;
    int v = b[0];
    if (v <= 250) as[0].wang = v * PI2 / 251;
    else if (v == 251) { aib[0] = 'p'; ai_emit(1); }
    else if (v == 253) as[0].boost = 1;
    else if (v == 254) as[0].boost = 0;
}
static void ai_spawn_me(void) {
    AS *s = &as[0];
    float x = AI_G, y = AI_G, bestsp = -1e9f;   // the roomiest of many tries near the middle
    for (int t = 0; t < 80; t++) {
        float r = sqrtf(frand()) * AI_FLUX * 0.6f, a = frand() * PI2, cx = AI_G + cosf(a) * r, cy = AI_G + sinf(a) * r, sp = ai_space(cx, cy);
        if (sp > bestsp) { bestsp = sp; x = cx; y = cy; }
        if (sp > 500) break;
    }
    as[0].alive = 0;
    ai_make_body(s, x, y, frand() * PI2, 2);
    s->alive = 1; s->bot = 0; s->id = ai_nextid++; s->fam = 0; s->sp = nsp1 + nsp2; s->boost = 0; s->boostAcc = 0;
    snprintf(s->nk, sizeof s->nk, "%s", sv.nick); s->cv = sv.skin % NSKIN;
    ai_send_snake(s);
}
static void ai_begin(void) {
    ai_stop(); reset_world();
    offline = 1; ai_steps = 0; ai_acc = 0; ai_lbT = 0; ai_mmT = 0; ai_nextid = 1;
    errmsg[0] = 0; stayed = 0; server_ip[0] = 0; server_port = 0;
    set_state(ST_JOIN);
    // world settings, the same numbers the real servers use (smaller world)
    int m = 0; aib[m++] = 'a';
    m = pu24(m, AI_G); m = pu16(m, 411); m = pu16(m, AI_FC); m = pu16(m, 0);
    aib[m++] = 48; m = pu16(m, 539); m = pu16(m, 40); m = pu16(m, 1400);
    m = pu16(m, 33); m = pu16(m, 28); m = pu16(m, 430);
    aib[m++] = PROTOCOL_VERSION; aib[m++] = AI_MSL; m = pu16(m, 0); m = pu24(m, AI_FLUX);
    ai_emit(m);
    nas = 1 + AID[2].nbots;
    ai_spawn_me();                         // the first snake sent is yours
    for (int i = 1; i < nas; i++) ai_spawn_bot(&as[i], 1);
    for (int i = 0; i < AI_FOOD; i++) ai_food_random();
    ai_body_grid(); ai_food_grid();
    ai_leaderboard(); ai_minimap();
}
static void ai_update(float dt) {
    if (!offline) return;
    ai_acc += dt; if (ai_acc > 200) ai_acc = 200;   // don't spiral after a long pause
    while (ai_acc >= AI_STEP) { ai_acc -= AI_STEP; ai_step(); }
    ai_lbT += dt; if (ai_lbT >= 1000) { ai_lbT = 0; ai_leaderboard(); }
    ai_mmT += dt; if (ai_mmT >= 1000) { ai_mmT = 0; ai_minimap(); }
}
