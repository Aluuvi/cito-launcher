# Cito Client

A free launcher and mod overlay for Roblox on Windows: keystrokes, CPS, crosshair, now playing, playtime, shaders, custom cursors and more. Not made by, approved by or connected to Roblox.

- **Download:** `CitoClient.exe`. No installer. Needs Windows 10 or 11.
- **All the code:** `CitoClient.cs`, one file.
- **Build it yourself:** double-click `build.bat`. It uses the compiler that comes with Windows and makes `CitoClient-mine.exe`. Its fingerprint won't match the download, because a different compiler built that one.
- **Menu:** tap Right Shift in Roblox.

## What it touches

It never opens the Roblox process, files or logs, never sends clicks or keys to the game, and never asks for a login. Mods are normal see-through windows on top of the game. It goes online for public Roblox info (game search, names, avatars and thumbnails), and for a ping if you turn that mod on.

Settings are saved in `%AppData%\CitoClient`. Screenshots go in `Pictures\Cito`.

## Updating the website

Replace `CitoClient.exe` and `CitoClient.cs`, then upload the new `CitoClient.exe` to https://www.virustotal.com. The page works out the new fingerprint and report link by itself.

MIT license.
