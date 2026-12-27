// Slither3DS - platform independent game core
#ifndef GAME_H
#define GAME_H
#include <stdint.h>

// same bit values as libctru KEY_*
enum {
    K_A = 1 << 0, K_B = 1 << 1, K_SELECT = 1 << 2, K_START = 1 << 3,
    K_DRIGHT = 1 << 4, K_DLEFT = 1 << 5, K_DUP = 1 << 6, K_DDOWN = 1 << 7,
    K_R = 1 << 8, K_L = 1 << 9, K_X = 1 << 10, K_Y = 1 << 11,
    K_ZL = 1 << 14, K_ZR = 1 << 15, K_TOUCH = 1 << 20
};

typedef struct {
    uint32_t held, down;
    int cx, cy;      // circle pad  (-156..156), +y = up
    int touching, tx, ty;
} GInput;

void game_init(const void *save, int savelen);
int  game_update(const GInput *in, float dt_ms);     // returns 1 to quit
void game_draw_top(uint16_t *fb);                    // 400x240 RGB565, 3DS rotated layout
void game_draw_bottom(uint16_t *fb);                 // 320x240 RGB565, 3DS rotated layout
int  game_save_blob(const void **data, int *len);    // 1 if changed since last call
void game_shutdown(void);
void game_set_music(const void *data, unsigned size);   // IMA2 data (menu music)
void game_audio(int16_t *out, int frames);               // 22050 Hz stereo

// provided by the platform (main.c / sim)
int  plat_http_get(const char *url, char *out, int max);       // bytes read or -1
int  plat_keyboard(char *buf, int max, const char *hint);      // 1 if the user confirmed
int  plat_read_file(const char *name, char *out, int max);     // optional overrides on SD
#endif
