# Slither 3DS

An unofficial [slither.io](https://slither.io) client for the Nintendo 3DS. It connects to the **real slither.io servers**, so you play against everyone else online.

Made by **CrazyCameraCatGamez**.

## Install
Scan this QR code with FBI on your 3DS:

![QR code](Slither3DS_QR.png)

Or download `Slither3DS.cia` from the [latest release](../../releases/latest) and install it with FBI.

## Controls
| Button | Action |
|---|---|
| Circle Pad / D-Pad | Steer |
| Touch screen | Steer toward where you touch (touch near the edge to boost) |
| A / B / R / ZR | Boost |
| X / Y | Zoom in / out |
| START | Leave the game |
| SELECT (title screen) | Music on/off |

On the title screen, L/R changes your skin and Y (or tapping the box) sets your nickname.

## Notes
- Your 3DS needs to be connected to the internet.
- The game finds the closest server automatically. To force one, put a file `sdmc:/3ds/Slither3DS/server.txt` containing `ip:port`.
- slither.io sometimes updates its network protocol. If the game says the protocol changed, it needs an update.

## Credits
- Network protocol, login handshake and skin tables ported from **[vlither](https://github.com/for-loop9/vlither)** by for-loop9 (GPL-3.0).
- Menu music: slither.io soundtrack.
- slither.io, its name, logo, artwork and music belong to Lowtech Studios / Steve Howse. This project is not affiliated with or endorsed by them.
- Game code built with Claude.

## License
GPL-3.0 (see `LICENSE`), because it is based on vlither.
