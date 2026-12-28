// Cito Client: Roblox game launcher + overlay mods.
// Rules this app keeps, from Roblox's third-party app post of 2026-12-11:
// it never touches the Roblox process, files or logs, never sends input to the game, and never asks for a login.
// The now playing mod asks Windows what is playing, screenshots are pictures of the screen, and play time is counted while Roblox is the window in front.
// It only asks Roblox for public info: names and pictures of usernames you type in, game search, and pictures of those games.
// The overlay is a set of normal always-on-top windows.
// To hide the mods while chat is open, it looks at a small patch of the screen: the chat button at the top left of the game.
// Build against https://github.com/mono/reference-assemblies (v4.5), not the libraries that ship with mcs: those have methods Windows lacks.
using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Drawing;
using System.Drawing.Drawing2D;
using System.Drawing.Imaging;
using System.Drawing.Text;
using System.IO;
using System.Linq;
using System.Net;
using System.Net.NetworkInformation;
using System.Runtime.InteropServices;
using System.Text.RegularExpressions;
using System.Security.Principal;
using System.Threading;
using System.Threading.Tasks;
using System.Windows.Forms;

[assembly: System.Reflection.AssemblyTitle("Cito Client")]
[assembly: System.Reflection.AssemblyVersion("1.0.0.0")]

static class Native
{
    [StructLayout(LayoutKind.Sequential)] public struct POINT { public int X, Y; }
    [StructLayout(LayoutKind.Sequential)] public struct SIZE { public int W, H; }
    [StructLayout(LayoutKind.Sequential)] public struct RECT { public int L, T, R, B; }
    [StructLayout(LayoutKind.Sequential, Pack = 1)] public struct BLEND { public byte Op, Flags, Alpha, Format; }

    [DllImport("user32.dll")] public static extern short GetAsyncKeyState(int vk);
    [DllImport("user32.dll")] public static extern IntPtr GetForegroundWindow();
    [DllImport("user32.dll")] public static extern int GetWindowThreadProcessId(IntPtr h, out int pid);
    [DllImport("user32.dll")] public static extern bool GetClientRect(IntPtr h, out RECT r);
    [DllImport("user32.dll")] public static extern bool GetWindowRect(IntPtr h, out RECT r);
    [DllImport("user32.dll")] public static extern bool ClientToScreen(IntPtr h, ref POINT p);
    [DllImport("user32.dll")] public static extern bool IsWindow(IntPtr h);
    [DllImport("user32.dll")] public static extern bool IsIconic(IntPtr h);
    [DllImport("user32.dll")] public static extern bool SetProcessDPIAware();
    [DllImport("user32.dll")] public static extern bool SetForegroundWindow(IntPtr h);
    [DllImport("user32.dll")] public static extern bool RegisterHotKey(IntPtr h, int id, int mods, int vk);
    [DllImport("user32.dll")] public static extern void keybd_event(byte vk, byte scan, int flags, IntPtr extra);
    [DllImport("user32.dll")] public static extern int GetWindowLong(IntPtr h, int i);
    [DllImport("user32.dll")] public static extern bool GetClipCursor(out RECT r);
    [DllImport("user32.dll")] public static extern bool SetWindowPos(IntPtr h, IntPtr after, int x, int y, int w, int hh, int flags);
    [DllImport("user32.dll")] public static extern int SetWindowLong(IntPtr h, int i, int v);
    [DllImport("user32.dll")] public static extern IntPtr GetDC(IntPtr h);
    [DllImport("user32.dll")] public static extern int ReleaseDC(IntPtr h, IntPtr dc);
    [DllImport("user32.dll")] public static extern bool UpdateLayeredWindow(IntPtr h, IntPtr dst, ref POINT pos, ref SIZE size, IntPtr src, ref POINT srcPos, int key, ref BLEND blend, int flags);
    [DllImport("magnification.dll")] public static extern bool MagInitialize();
    [DllImport("magnification.dll")] public static extern bool MagUninitialize();
    [DllImport("magnification.dll")] public static extern bool MagShowSystemCursor(bool show);
    [DllImport("dwmapi.dll")] public static extern int DwmFlush();
    [DllImport("magnification.dll")] public static extern bool MagSetFullscreenColorEffect(float[] matrix);
    [DllImport("dwmapi.dll")] public static extern int DwmSetWindowAttribute(IntPtr h, int attr, ref int value, int size);
    [DllImport("uxtheme.dll", CharSet = CharSet.Unicode)] public static extern int SetWindowTheme(IntPtr h, string app, string ids);
    [DllImport("gdi32.dll")] public static extern IntPtr CreateCompatibleDC(IntPtr dc);
    [DllImport("gdi32.dll")] public static extern bool DeleteDC(IntPtr dc);
    [DllImport("gdi32.dll")] public static extern IntPtr SelectObject(IntPtr dc, IntPtr o);
    [DllImport("gdi32.dll")] public static extern bool DeleteObject(IntPtr o);

    [StructLayout(LayoutKind.Sequential)] public struct MEMORY { public int Size, Load; public ulong A, B, C, D, E, F, G; }
    [DllImport("kernel32.dll")] public static extern bool GlobalMemoryStatusEx(ref MEMORY m);
    [DllImport("kernel32.dll")] public static extern bool GetSystemTimes(out long idle, out long kernel, out long user);

    public delegate void EventCallback(IntPtr record);
    [DllImport("advapi32.dll", CharSet = CharSet.Unicode, ExactSpelling = true)] public static extern int StartTraceW(out ulong session, string name, IntPtr props);
    [DllImport("advapi32.dll", CharSet = CharSet.Unicode, ExactSpelling = true)] public static extern int ControlTraceW(ulong session, string name, IntPtr props, int code);
    [DllImport("advapi32.dll")] public static extern int EnableTraceEx2(ulong session, ref Guid provider, int code, byte level, ulong any, ulong all, int timeout, IntPtr args);
    [DllImport("advapi32.dll", ExactSpelling = true, SetLastError = true)] public static extern ulong OpenTraceW(IntPtr logfile);
    [DllImport("advapi32.dll")] public static extern int ProcessTrace(ref ulong trace, int count, IntPtr start, IntPtr end);
    [DllImport("advapi32.dll")] public static extern int CloseTrace(ulong trace);
}

// Counts frames from the event Windows logs each time an app shows one (DXGI Present).
// Nothing is injected into Roblox. Windows only shares these events with administrators.
static class Fps
{
    const string Session = "CitoClientFps";
    static readonly Queue<long> frames = new Queue<long>();
    static readonly Native.EventCallback callback = OnEvent; // held here so it is never garbage collected
    static DateTime lastEvent;
    static bool running;
    public static volatile int Pid;

    // Offsets are the 64-bit EVENT_TRACE_PROPERTIES layout, with the session name stored after it.
    static IntPtr Props()
    {
        int size = 120 + 2 * (Session.Length + 1);
        var p = Marshal.AllocHGlobal(size);
        Marshal.Copy(new byte[size], 0, p, size);
        Marshal.WriteInt32(p, 0, size);
        Marshal.WriteInt32(p, 40, 1);        // timestamp clock: QPC
        Marshal.WriteInt32(p, 44, 0x20000);  // WNODE_FLAG_TRACED_GUID
        Marshal.WriteInt32(p, 48, 64);       // buffer size in KB
        Marshal.WriteInt32(p, 64, 0x100);    // real-time
        Marshal.WriteInt32(p, 68, 1);        // hand over events every second
        Marshal.WriteInt32(p, 116, 120);     // where the name goes
        return p;
    }

    // Returns 0, or a Windows error code (5 = needs administrator).
    public static int Start()
    {
        if (running) return 0;
        Stop(); // a crash can leave an old session behind
        var props = Props();
        ulong session;
        int err = Native.StartTraceW(out session, Session, props);
        Marshal.FreeHGlobal(props);
        if (err != 0) return err;
        running = true;

        var dxgi = new Guid("CA11C036-0102-4A2D-A6AD-F03CFED5D3C9");
        err = Native.EnableTraceEx2(session, ref dxgi, 1, 5, 0, 0, 0, IntPtr.Zero);
        if (err != 0) { Stop(); return err; }

        // 64-bit EVENT_TRACE_LOGFILEW
        var log = Marshal.AllocHGlobal(448);
        Marshal.Copy(new byte[448], 0, log, 448);
        var name = Marshal.StringToHGlobalUni(Session);
        Marshal.WriteIntPtr(log, 8, name);
        Marshal.WriteInt32(log, 28, 0x10000100); // real-time, EVENT_RECORD callback
        Marshal.WriteIntPtr(log, 424, Marshal.GetFunctionPointerForDelegate(callback));
        ulong trace = Native.OpenTraceW(log);
        err = Marshal.GetLastWin32Error();
        Marshal.FreeHGlobal(log);
        Marshal.FreeHGlobal(name);
        if (trace == ulong.MaxValue) { Stop(); return err == 0 ? -1 : err; }
        new Thread(() => { Native.ProcessTrace(ref trace, 1, IntPtr.Zero, IntPtr.Zero); Native.CloseTrace(trace); }) { IsBackground = true }.Start();
        return 0;
    }

    public static void Stop()
    {
        var props = Props();
        Native.ControlTraceW(0, Session, props, 1);
        Marshal.FreeHGlobal(props);
        running = false;
    }

    static void OnEvent(IntPtr rec)
    {
        // EVENT_RECORD: process at 12, time (100 ns) at 16, provider at 24, event id at 40. 42 = Present started.
        if (Marshal.ReadInt32(rec, 12) != Pid || Marshal.ReadInt16(rec, 40) != 42 || Marshal.ReadInt32(rec, 24) != unchecked((int)0xCA11C036)) return;
        long t = Marshal.ReadInt64(rec, 16);
        lock (frames)
        {
            frames.Enqueue(t);
            while (frames.Peek() <= t - 10000000) frames.Dequeue();
            lastEvent = DateTime.UtcNow;
        }
    }

    public static void Reset(int pid) { lock (frames) { Pid = pid; frames.Clear(); } }

    public static string Text()
    {
        if (!running) return "FPS off";
        lock (frames) return Stale() ? "-- FPS" : frames.Count + " FPS";
    }

    static bool Stale() { return (DateTime.UtcNow - lastEvent).TotalSeconds > 3 || frames.Count == 0; }
}

// One look: color grading for the whole screen, plus soft light and shade drawn over the game.
class Look
{
    public string Name;
    public float Saturation, Contrast, Red, Green, Blue, Vignette, Haze;
    public Color HazeColor;
}

// Colors use the filter in Windows' own Magnifier feature.
// Real shaders would have to be injected into Roblox, which gets accounts banned.
static class Shaders
{
    static Look New(string name, float sat, float con, float r, float g, float b, float vignette, float haze, int hr, int hg, int hb)
    {
        return new Look { Name = name, Saturation = sat, Contrast = con, Red = r, Green = g, Blue = b, Vignette = vignette, Haze = haze, HazeColor = Color.FromArgb(hr, hg, hb) };
    }
    public static readonly Look[] Looks =
    {
        New("Vivid", 1.42f, 1.12f, 1.05f, 1.05f, 1.05f, 0.20f, 0, 0, 0, 0),
        New("Golden hour", 1.30f, 1.08f, 1.14f, 1.03f, 0.80f, 0.20f, 0.17f, 255, 184, 96),
        New("Frost", 1.22f, 1.10f, 0.90f, 1.02f, 1.18f, 0.18f, 0.14f, 190, 228, 255),
        New("Film", 0.80f, 1.22f, 1.09f, 1.03f, 0.91f, 0.38f, 0, 0, 0, 0),
        New("Dream", 1.28f, 0.96f, 1.09f, 1.01f, 1.10f, 0.12f, 0.20f, 255, 196, 236),
        New("Night", 0.85f, 1.12f, 0.70f, 0.82f, 1.10f, 0.42f, 0.10f, 70, 100, 200),
    };
    public static readonly string[] Strengths = { "Soft", "Medium", "Strong" };
    static readonly float[] amounts = { 0.6f, 1f, 1.45f };
    static bool ready;
    static string applied = "";

    // Windows' 5 by 5 color matrix: rows are red, green, blue, alpha and a constant; columns are the results.
    public static float[] Matrix(float saturation, float contrast, float red, float green, float blue)
    {
        var light = new[] { 0.2126f, 0.7152f, 0.0722f };
        var gain = new[] { red, green, blue };
        var m = new float[25];
        for (int to = 0; to < 3; to++)
        {
            for (int from = 0; from < 3; from++)
                m[from * 5 + to] = contrast * gain[to] * (light[from] * (1 - saturation) + (from == to ? saturation : 0));
            m[20 + to] = (1 - contrast) / 2;
        }
        m[18] = m[24] = 1;
        return m;
    }

    static float Mix(float value, float k) { return 1 + (value - 1) * k; }
    public static float[] Matrix(int look, int strength)
    {
        if (look < 0) return Matrix(1, 1, 1, 1, 1);
        var l = Looks[look];
        float k = amounts[strength];
        return Matrix(Mix(l.Saturation, k), Mix(l.Contrast, k), Mix(l.Red, k), Mix(l.Green, k), Mix(l.Blue, k));
    }

    // Light falling from the top and darker corners.
    public static void Shade(Graphics g, float w, float h, int look, int strength)
    {
        var l = Looks[look];
        float k = amounts[strength];
        if (l.Haze > 0)
            using (var b = new LinearGradientBrush(new RectangleF(0, -1, w, h * 0.7f + 2), Color.FromArgb((int)(255 * l.Haze * k), l.HazeColor), Color.FromArgb(0, l.HazeColor), 90f))
                g.FillRectangle(b, 0, 0, w, h * 0.7f);
        using (var path = new GraphicsPath())
        {
            path.AddEllipse(-w * 0.25f, -h * 0.25f, w * 1.5f, h * 1.5f); // reaches past the corners
            using (var b = new PathGradientBrush(path))
            {
                // Many small steps along an S curve, so there is no visible ring.
                var steps = Enumerable.Range(0, 25).Select(i => i / 24f).ToArray();
                Func<float, Color> dark = p => { float d = Math.Max(0, Math.Min(1, (0.46f - p) / 0.42f)); return Color.FromArgb(Math.Min(255, (int)(255 * l.Vignette * k * d * d * (3 - 2 * d))), 0, 0, 0); };
                b.InterpolationColors = new ColorBlend { Colors = steps.Select(dark).ToArray(), Positions = steps };
                g.FillRectangle(b, 0, 0, w, h);
            }
        }
    }

    // A little landscape with the look on it, for the menu.
    public static Bitmap Preview(int w, int h, int look, int strength)
    {
        var scene = new Bitmap(w, h, PixelFormat.Format32bppArgb);
        using (var g = Graphics.FromImage(scene))
        {
            g.SmoothingMode = SmoothingMode.AntiAlias;
            g.ScaleTransform(w / 224f, h / 126f);
            using (var b = new LinearGradientBrush(new Rectangle(0, -1, 224, 92), Color.FromArgb(92, 160, 226), Color.FromArgb(206, 230, 245), 90f)) g.FillRectangle(b, 0, 0, 224, 90);
            Action<Color, PointF[]> poly = (c, p) => { using (var b = new SolidBrush(c)) g.FillPolygon(b, p); };
            using (var b = new SolidBrush(Color.FromArgb(250, 246, 214))) g.FillEllipse(b, 158, 14, 22, 22);
            poly(Color.FromArgb(120, 150, 178), new[] { new PointF(0, 88), new PointF(44, 44), new PointF(78, 72), new PointF(120, 36), new PointF(180, 80), new PointF(224, 56), new PointF(224, 96), new PointF(0, 96) });
            poly(Color.FromArgb(76, 148, 84), new[] { new PointF(0, 84), new PointF(70, 78), new PointF(150, 88), new PointF(224, 80), new PointF(224, 126), new PointF(0, 126) });
            poly(Color.FromArgb(188, 156, 116), new[] { new PointF(96, 126), new PointF(122, 84), new PointF(130, 84), new PointF(156, 126) });
            poly(Color.FromArgb(176, 84, 66), new[] { new PointF(30, 66), new PointF(62, 66), new PointF(62, 100), new PointF(30, 100) });
            poly(Color.FromArgb(130, 60, 50), new[] { new PointF(62, 66), new PointF(74, 60), new PointF(74, 93), new PointF(62, 100) });
            poly(Color.FromArgb(214, 178, 96), new[] { new PointF(26, 66), new PointF(46, 48), new PointF(78, 60), new PointF(64, 67) });
            poly(Color.FromArgb(48, 108, 62), new[] { new PointF(186, 48), new PointF(204, 92), new PointF(168, 92) });
            poly(Color.FromArgb(96, 70, 52), new[] { new PointF(183, 92), new PointF(189, 92), new PointF(189, 102), new PointF(183, 102) });
            g.ResetTransform();
            if (look >= 0) Shade(g, w, h, look, strength);
        }
        var m = Matrix(look, strength);
        var rows = new float[5][];
        for (int i = 0; i < 5; i++) rows[i] = m.Skip(i * 5).Take(5).ToArray();
        var done = new Bitmap(w, h, PixelFormat.Format32bppArgb);
        using (scene) using (var a = new ImageAttributes()) using (var g = Graphics.FromImage(done))
        {
            a.SetColorMatrix(new ColorMatrix(rows));
            g.DrawImage(scene, new Rectangle(0, 0, w, h), 0, 0, w, h, GraphicsUnit.Pixel, a);
        }
        return done;
    }

    public static bool Start() { return ready || (ready = Native.MagInitialize()); }

    // Look -1 is normal colors.
    public static void Apply(int look, int strength)
    {
        string wanted = look < 0 ? "" : look + "/" + strength;
        if (!ready || wanted == applied) return;
        if (!Native.MagSetFullscreenColorEffect(Matrix(look, strength))) Program.Log("Windows refused the color filter.");
        applied = wanted;
    }

    // Roblox uses the Windows cursor. The Magnifier feature can hide that without touching the game.
    static bool cursorHidden;
    public static void HideCursor(bool hide)
    {
        if (hide == cursorHidden || !Start()) return;
        cursorHidden = hide;
        if (!Native.MagShowSystemCursor(!hide)) Program.Log("Windows refused to " + (hide ? "hide" : "show") + " its cursor.");
    }

    public static void Stop() { HideCursor(false); Apply(-1, 0); if (ready) Native.MagUninitialize(); ready = false; }
}

// Finds a public Roblox profile by username, without signing in.
static class Account
{
    public static readonly string PictureFile = Path.Combine(Path.GetDirectoryName(Store.File), "avatar.png");

    // Only picture links on Roblox's own image servers are accepted.
    public static string ParsePicture(string json)
    {
        var m = Regex.Match(json, @"""imageUrl""\s*:\s*""(https://[a-z0-9-]+\.rbxcdn\.com/[^""\\\s]+)""");
        return m.Success ? m.Groups[1].Value : null;
    }

    // Null if there is no such user.
    public static Friend Find(string typed)
    {
        using (var web = new WebClient { Encoding = System.Text.Encoding.UTF8 })
        {
            web.Headers[HttpRequestHeader.ContentType] = "application/json";
            return Friend.ParseUser(web.UploadString("https://users.roblox.com/v1/usernames/users",
                "{\"usernames\":[\"" + typed + "\"],\"excludeBannedUsers\":false}"));
        }
    }

    // Null if Roblox has no picture ready. It draws new ones on request, so a second try can work.
    public static byte[] Picture(string id)
    {
        using (var web = new WebClient())
            for (int i = 0; i < 3; i++)
            {
                var url = ParsePicture(web.DownloadString("https://thumbnails.roblox.com/v1/users/avatar-headshot?userIds=" + id + "&size=150x150&format=Png&isCircular=false"));
                if (url != null) return web.DownloadData(url);
                Thread.Sleep(1500);
            }
        return null;
    }
}

// Someone you added on the Friends page. Roblox only shares whole friends lists with its own signed-in site and app.
class Friend
{
    public string Id, Name, Display;
    public Image Picture;
    public string PictureFile { get { return Path.Combine(Path.GetDirectoryName(Store.File), "friend-" + Id + ".png"); } }

    public static string Text(string json, string key)
    {
        var m = Regex.Match(json, "\"" + key + "\"\\s*:\\s*\"((?:[^\"\\\\]|\\\\.)*)\"");
        return m.Success ? Regex.Unescape(m.Groups[1].Value) : "";
    }

    // Null if the reply holds no user.
    public static Friend ParseUser(string json)
    {
        var id = Regex.Match(json, @"""id""\s*:\s*(\d{1,19})");
        var f = new Friend { Id = id.Groups[1].Value, Name = Text(json, "name"), Display = Regex.Replace(Text(json, "displayName"), @"\s+", " ").Trim() };
        if (!id.Success || !Prefs.ValidName(f.Name)) return null;
        if (f.Display == "") f.Display = f.Name;
        return f;
    }
}

class Game { public string Id, Name; }

// A game found by searching. Roblox's search is public, so this needs no login.
class Found
{
    public string Universe, Id, Name;
    public long Players, Up, Down;
    public Image Picture;

    public static List<Found> Parse(string json)
    {
        var all = new List<Found>();
        foreach (var part in Regex.Split(json, "\"contentGroupType\"\\s*:").Skip(1))
        {
            Func<string, string> number = key => { var m = Regex.Match(part, "\"" + key + "\"\\s*:\\s*(\\d{1,18})\\b"); return m.Success ? m.Groups[1].Value : null; };
            var f = new Found { Universe = number("universeId"), Id = number("rootPlaceId"), Name = Regex.Replace(Friend.Text(part, "name") ?? "", @"\s+", " ").Trim() };
            if (f.Universe == null || f.Id == null || f.Id == "0" || f.Name == "" || all.Any(k => k.Id == f.Id)) continue;
            if (Regex.IsMatch(part, "\"isSponsored\"\\s*:\\s*true") || Friend.Text(part, "contentMaturity") == "restricted") continue; // no ads, and nothing meant for adults only
            f.Players = long.Parse(number("playerCount") ?? "0"); f.Up = long.Parse(number("totalUpVotes") ?? "0"); f.Down = long.Parse(number("totalDownVotes") ?? "0");
            all.Add(f);
        }
        return all;
    }

    public static List<Found> Search(string text)
    {
        using (var web = new WebClient { Encoding = System.Text.Encoding.UTF8 })
            return Parse(web.DownloadString("https://apis.roblox.com/search-api/omni-search?searchQuery=" + Uri.EscapeDataString(text) + "&pageToken=&sessionId=" + Guid.NewGuid() + "&pageType=all"));
    }

    // Game icons by universe.
    public static Dictionary<string, string> ParseIcons(string json)
    {
        var all = new Dictionary<string, string>();
        foreach (var part in Regex.Split(json, "\"targetId\"\\s*:\\s*").Skip(1))
        {
            var url = Account.ParsePicture(part);
            if (url != null) all[Regex.Match(part, @"^\d*").Value] = url;
        }
        return all;
    }

    static string Short(long n) { return n < 1000 ? n.ToString() : (n < 1000000 ? n / 1000.0 : n / 1000000.0).ToString("0.#", System.Globalization.CultureInfo.InvariantCulture) + (n < 1000000 ? "K" : "M"); }
    public string Stats { get { return Short(Players) + " playing" + (Up + Down == 0 ? "" : ", " + Up * 100 / (Up + Down) + "% like it"); } }
}

class Recent
{
    public string Id, Name;
    public DateTime When;
    public string PictureFile { get { return Path.Combine(Path.GetDirectoryName(Store.File), "game-" + Id + ".png"); } }

    // The game's own thumbnail, which Roblox shows publicly on its page. Null if it has none.
    public static byte[] Thumbnail(string id)
    {
        using (var web = new WebClient())
        {
            var universe = Regex.Match(web.DownloadString("https://apis.roblox.com/universes/v1/places/" + id + "/universe"), @"""universeId""\s*:\s*(\d+)");
            if (!universe.Success) return null;
            var url = Account.ParsePicture(web.DownloadString("https://thumbnails.roblox.com/v1/games/multiget/thumbnails?universeIds=" + universe.Groups[1].Value + "&countPerUniverse=1&defaults=true&size=384x216&format=Png&isCircular=false"));
            return url == null ? null : web.DownloadData(url);
        }
    }

    public string WhenText()
    {
        var day = When.Date;
        return (day == DateTime.Today ? "Today" : day == DateTime.Today.AddDays(-1) ? "Yesterday" : When.ToString("MMM d")) + ", " + When.ToShortTimeString();
    }
}

class Prefs
{
    public static readonly int[] Sizes = { 75, 100, 125, 150 };
    public static readonly string[] Crosses = { "Plus", "Dot", "Circle" };
    public Color Accent = Color.FromArgb(255, 182, 39);
    public int Size = 100, Cross, Shader, Strength = 1;
    public int Pointer = Pointers.Default, LockPointer = Pointers.Default, PointerSize = 22;
    public bool UploadAtCorner = true;
    // Games started with Play, newest first. This is Cito Client's own list, not Roblox data.
    public readonly List<Recent> Recents = new List<Recent>();
    public readonly List<Friend> Friends = new List<Friend>();
    public void Played(Game g, DateTime when)
    {
        Recents.RemoveAll(x => x.Id == g.Id);
        Recents.Insert(0, new Recent { Id = g.Id, Name = g.Name, When = when });
        if (Recents.Count > 8) Recents.RemoveAt(8);
    }
    public static bool ValidName(string name) { return Regex.IsMatch(name, @"^[A-Za-z0-9_]{3,20}$"); }
    public string UserName = "", Note = "Type your note in the menu";
    public bool SkippedAccount;
    public int BestCps;
    // Seconds played, by day and game. Counted by Cito Client itself.
    public readonly List<Stint> Stints = new List<Stint>();
    public void AddTime(DateTime day, string id, string name, double seconds)
    {
        var t = Stints.Find(k => k.Day == day.Date && k.Id == id);
        if (t == null) Stints.Add(t = new Stint { Day = day.Date, Id = id, Name = name });
        t.Seconds += seconds;
    }
    public double PlayedOn(DateTime day) { return Stints.Where(k => k.Day == day.Date).Sum(k => k.Seconds); }

    // Setups you can switch between. The one in use lives in the ordinary settings; its Lines are only up to date after a switch.
    public readonly List<Profile> Profiles = new List<Profile> { new Profile { Name = "Main" } };
    public int Profile;
}

class Stint { public DateTime Day; public string Id, Name; public double Seconds; }

class Profile
{
    public string Name;
    public List<string> Lines = new List<string>();
    public static string Clean(string name) { return Regex.Replace(name, @"\s+", " ").Trim(); }
}

class Mod
{
    public string Key, Name, Info;
    public bool On, Centered, Selected; // selected: the one the arrow keys move
    public int HomeX, HomeY;        // default spot
    // What you can change in its editor. Percent 0 and an empty Tint mean the same as the Look page.
    public int Style, Show, Percent, Back = 2;
    public Color Tint;
    public static readonly string[] Backs = { "None", "Light", "Normal", "Solid" };
    public int BackAlpha { get { return new[] { 0, 80, 150, 235 }[Back]; } }
    public Action<Graphics, Pen> Icon; // drawn on a 20 by 20 grid
    public ModCard Card;
    public Switch Toggle;
    public Point Pos;
    public Size Size;
    public Func<string> State;      // redrawn only when this changes
    public Action<Graphics> Draw;
    public Overlay Win;
}

static class Store
{
    public static readonly string File = Path.Combine(
        Environment.GetFolderPath(Environment.SpecialFolder.ApplicationData), "CitoClient", "settings.txt");

    // Accepts a place ID, a roblox.com/games link, or anything with placeId=. Returns null if there is no ID in it.
    public static Game ParseGame(string text, string name)
    {
        text = text.Trim();
        var m = Regex.Match(text, @"^(\d{1,19})$");
        if (!m.Success) m = Regex.Match(text, @"roblox\.com/(?:[a-z-]+/)?games/(\d{1,19})(?:/([^/?#]+))?", RegexOptions.IgnoreCase);
        if (!m.Success) m = Regex.Match(text, @"[?&/]placeId=(\d{1,19})", RegexOptions.IgnoreCase);
        if (!m.Success) return null;
        name = Regex.Replace(name, @"\s+", " ").Trim();
        if (name == "" && m.Groups[2].Success)
            name = Regex.Replace(Uri.UnescapeDataString(m.Groups[2].Value), @"[-\s]+", " ").Trim();
        return new Game { Id = m.Groups[1].Value, Name = name == "" ? "Game " + m.Groups[1].Value : name };
    }

    // The part of the settings that belongs to a profile.
    public static List<string> Setup(List<Mod> mods, Prefs prefs)
    {
        return mods.SelectMany(m => new[] { "mod\t" + m.Key + "\t" + (m.On ? 1 : 0) + "\t" + m.Pos.X + "\t" + m.Pos.Y,
                "opt\t" + m.Key + "\t" + m.Style + "\t" + m.Show + "\t" + m.Percent + "\t" + m.Back + "\t" + m.Tint.ToArgb() })
            .Concat(new[] { "color\t" + prefs.Accent.ToArgb(), "size\t" + prefs.Size, "cross\t" + prefs.Cross, "shader\t" + prefs.Shader + "\t" + prefs.Strength,
                "pointer\t" + prefs.Pointer + "\t" + prefs.LockPointer + "\t" + prefs.PointerSize + "\t" + (prefs.UploadAtCorner ? 1 : 0) }).ToList();
    }

    public static void Save(List<Game> games, List<Mod> mods, Prefs prefs)
    {
        var lines = games.Select(g => "game\t" + g.Id + "\t" + g.Name)
            .Concat(Setup(mods, prefs))
            .Concat(prefs.Profiles.SelectMany((f, i) => new[] { "profile\t" + (i == prefs.Profile ? 1 : 0) + "\t" + f.Name }.Concat(f.Lines.Where(l => i != prefs.Profile).Select(l => "in\t" + l))))
            .Concat(prefs.Stints.Where(t => t.Day > DateTime.Today.AddDays(-60)).Select(t => "time\t" + t.Day.Ticks + "\t" + t.Id + "\t" + (int)t.Seconds + "\t" + t.Name))
            .Concat(new[] { "best\t" + prefs.BestCps, "user\t" + prefs.UserName, "skip\t" + (prefs.SkippedAccount ? 1 : 0), "note\t" + prefs.Note.Replace('\t', ' ') })
            .Concat(prefs.Recents.Select(x => "recent\t" + x.Id + "\t" + x.When.Ticks + "\t" + x.Name))
            .Concat(prefs.Friends.Select(f => "friend\t" + f.Id + "\t" + f.Name + "\t" + f.Display));
        Directory.CreateDirectory(Path.GetDirectoryName(File));
        var tmp = File + ".tmp";
        System.IO.File.WriteAllLines(tmp, lines);
        if (System.IO.File.Exists(File)) System.IO.File.Replace(tmp, File, null);
        else System.IO.File.Move(tmp, File);
    }

    // False if the line is not part of a setup.
    public static bool ReadSetup(string line, List<Mod> mods, Prefs prefs)
    {
        var p = line.Split('\t');
        int x, y, c;
        if (p[0] == "mod" && p.Length == 5 && int.TryParse(p[3], out x) && int.TryParse(p[4], out y))
        {
            var m = mods.Find(k => k.Key == p[1]);
            if (m != null) { m.On = p[2] == "1"; m.Pos = new Point(x, y); }
        }
        else if (p[0] == "opt" && p.Length == 7 && mods.Any(k => k.Key == p[1]))
        {
            var m = mods.Find(k => k.Key == p[1]);
            var n = new int[5];
            for (int i = 0; i < 5; i++) if (!int.TryParse(p[i + 2], out n[i])) return true;
            if (n[0] >= 0 && n[0] < Keycaps.Styles.Length) m.Style = n[0];
            if (n[1] >= 0 && n[1] < 4) m.Show = n[1];
            if (n[2] == 0 || Prefs.Sizes.Contains(n[2])) m.Percent = n[2];
            if (n[3] >= 0 && n[3] < Mod.Backs.Length) m.Back = n[3];
            m.Tint = n[4] == 0 ? Color.Empty : Color.FromArgb(255, Color.FromArgb(n[4]));
        }
        else if (p[0] == "color" && p.Length == 2 && int.TryParse(p[1], out c))
            prefs.Accent = Color.FromArgb(255, Color.FromArgb(c));
        else if (p[0] == "size" && p.Length == 2 && int.TryParse(p[1], out c) && Prefs.Sizes.Contains(c))
            prefs.Size = c;
        else if (p[0] == "cross" && p.Length == 2 && int.TryParse(p[1], out c) && c >= 0 && c < Prefs.Crosses.Length)
            prefs.Cross = c;
        else if (p[0] == "shader" && p.Length >= 2 && int.TryParse(p[1], out c) && c >= 0 && c < Shaders.Looks.Length)
        {
            prefs.Shader = c;
            if (p.Length == 3 && int.TryParse(p[2], out c) && c >= 0 && c < Shaders.Strengths.Length) prefs.Strength = c;
        }
        else if (p[0] == "pointer" && p.Length == 5 && int.TryParse(p[1], out x) && int.TryParse(p[2], out y) && int.TryParse(p[3], out c)
            && x >= -1 && x <= Pointers.Upload && y >= -1 && y <= Pointers.Upload)
        { prefs.Pointer = x; prefs.LockPointer = y; if (Pointers.Sizes.Contains(c)) prefs.PointerSize = c; prefs.UploadAtCorner = p[4] == "1"; }
        else return false;
        return true;
    }

    // Skips any line it can't read, so a damaged file never stops the app from opening.
    public static bool Load(List<Game> games, List<Mod> mods, Prefs prefs)
    {
        if (!System.IO.File.Exists(File)) return false;
        bool first = true;
        foreach (var line in System.IO.File.ReadAllLines(File))
        {
            var p = line.Split('\t');
            int c;
            long ticks;
            if (p[0] == "game" && p.Length == 3 && Regex.IsMatch(p[1], @"^\d{1,19}$"))
                games.Add(new Game { Id = p[1], Name = p[2] });
            else if (ReadSetup(line, mods, prefs)) { }
            else if (p[0] == "profile" && p.Length == 3 && p[2] != "")
            {
                if (first) prefs.Profiles.Clear();
                first = false;
                if (p[1] == "1") prefs.Profile = prefs.Profiles.Count;
                prefs.Profiles.Add(new Profile { Name = p[2] });
            }
            else if (p[0] == "in" && !first && p.Length > 1) prefs.Profiles.Last().Lines.Add(line.Substring(3));
            else if (p[0] == "time" && p.Length == 5 && long.TryParse(p[1], out ticks) && ticks > 0 && ticks < DateTime.MaxValue.Ticks && int.TryParse(p[3], out c) && c > 0)
                prefs.AddTime(new DateTime(ticks), p[2], p[4], c);
            else if (p[0] == "best" && p.Length == 2 && int.TryParse(p[1], out c) && c >= 0) prefs.BestCps = c;
            else if (p[0] == "user" && p.Length == 2 && Prefs.ValidName(p[1])) prefs.UserName = p[1];
            else if (p[0] == "recent" && p.Length == 4 && Regex.IsMatch(p[1], @"^\d{1,19}$") && long.TryParse(p[2], out ticks) && ticks > 0 && ticks < DateTime.MaxValue.Ticks)
                prefs.Recents.Add(new Recent { Id = p[1], When = new DateTime(ticks), Name = p[3] });
            else if (p[0] == "friend" && p.Length == 4 && Regex.IsMatch(p[1], @"^\d{1,19}$") && Prefs.ValidName(p[2]) && p[3] != "")
                prefs.Friends.Add(new Friend { Id = p[1], Name = p[2], Display = p[3] });
            else if (p[0] == "skip" && p.Length == 2) prefs.SkippedAccount = p[1] == "1";
            else if (p[0] == "note" && p.Length == 2) prefs.Note = p[1];
        }
        return true;
    }
}

// How one key of the keystrokes mod looks.
static class Keycaps
{
    public static readonly string[] Styles = { "Round", "Outline", "Glass", "Neon", "Pixel" };

    // press goes from 0 (up) to 1 (held).
    public static void Draw(Graphics g, int style, string text, RectangleF r, float press, Color accent, int backAlpha)
    {
        bool d = press > 0.5f;
        var back = Color.FromArgb(backAlpha, Ui.Bg);
        float size = text.Length > 1 ? 15 : 20;
        if (style == 4)
        {
            // Square, with a thick bottom edge that goes away when the key is pushed in.
            float drop = 4 * press;
            using (var b = new SolidBrush(d ? ControlPaint.Dark(accent, 0.1f) : Color.FromArgb(Math.Max(backAlpha, 60), 96, 102, 120))) g.FillRectangle(b, r.X, r.Y + drop, r.Width, r.Height - drop);
            var face = new RectangleF(r.X + 2, r.Y + 2 + drop, r.Width - 4, r.Height - 8);
            using (var b = new SolidBrush(d ? accent : Color.FromArgb(Math.Max(backAlpha, 60), 44, 48, 60))) g.FillRectangle(b, face);
            Say(g, text, "Consolas", size, d ? Ui.On(accent) : Color.White, face, backAlpha > 0);
            return;
        }
        float k = 1 - 0.07f * press; // a held key shrinks a little
        r = new RectangleF(r.X + r.Width * (1 - k) / 2, r.Y + r.Height * (1 - k) / 2, r.Width * k, r.Height * k);
        if (style == 3) r.Inflate(-3, -3);
        using (var path = Ui.Round(r, style == 1 ? 12 : 15))
        {
            if (style == 0) using (var b = new SolidBrush(d ? accent : back)) g.FillPath(b, path);
            else if (style == 1)
            {
                using (var b = new SolidBrush(d ? accent : Color.FromArgb(backAlpha / 3, Ui.Bg))) g.FillPath(b, path);
                r.Inflate(-1.5f, -1.5f);
                using (var ring = Ui.Round(r, 11)) using (var pen = new Pen(d ? accent : Color.White, 2)) g.DrawPath(pen, ring);
            }
            else if (style == 2)
            {
                var full = RectangleF.Inflate(r, 1, 1);
                using (var b = new SolidBrush(Color.FromArgb(backAlpha / 3, Ui.Bg))) g.FillPath(b, path);
                using (var b = new LinearGradientBrush(full, Color.FromArgb(d ? 235 : 110, d ? accent : Color.White), Color.FromArgb(d ? 150 : 25, d ? accent : Color.White), 90f)) g.FillPath(b, path);
                r.Inflate(-1, -1);
                using (var ring = Ui.Round(r, 14)) using (var pen = new Pen(Color.FromArgb(170, 255, 255, 255), 1.2f)) g.DrawPath(pen, ring);
            }
            else
            {
                using (var b = new SolidBrush(d ? Color.FromArgb(120, accent) : back)) g.FillPath(b, path);
                for (int i = 3; i >= 1; i--) using (var pen = new Pen(Color.FromArgb(d ? 70 : 35, accent), i * 2.2f)) g.DrawPath(pen, path);
                using (var pen = new Pen(accent, 1.6f)) g.DrawPath(pen, path);
            }
        }
        var ink = style == 3 ? d ? Color.White : accent : d ? Ui.On(accent) : Color.White;
        Say(g, text, "Segoe UI", size, ink, r, d || style == 0 && backAlpha > 0);
    }

    // Without a solid key behind it, the letter gets a dark shadow so it shows on a bright sky.
    static void Say(Graphics g, string text, string font, float size, Color ink, RectangleF r, bool solid)
    {
        using (var f = new Font(font, size, FontStyle.Bold, GraphicsUnit.Pixel)) using (var b = new SolidBrush(ink)) using (var dark = new SolidBrush(Color.FromArgb(150, 0, 0, 0)))
        using (var sf = new StringFormat { Alignment = StringAlignment.Center, LineAlignment = StringAlignment.Center, FormatFlags = StringFormatFlags.NoWrap })
        {
            if (!solid) g.DrawString(text, f, dark, new RectangleF(r.X + 1, r.Y + 1.5f, r.Width, r.Height), sf);
            g.DrawString(text, f, b, r, sf);
        }
    }
}

// What Windows says is playing: the same info as its own volume pop-up. Needs Windows 10 or newer.
// Those Windows parts can't be built against here, so they are looked up by name while running.
static class Media
{
    public class Song { public string Title = "", Artist = ""; public bool Playing; public double Position, Length; public DateTime At; }
    public static volatile Song Now = new Song();
    public static volatile bool Failed;
    static volatile bool wanted;
    static int running;

    public static bool Wanted
    {
        set
        {
            wanted = value;
            if (value && Interlocked.Exchange(ref running, 1) == 0) new Thread(Watch) { IsBackground = true }.Start();
        }
    }

    static Type Find(string name) { return Type.GetType("Windows.Media.Control.GlobalSystemMediaTransportControls" + name + ", Windows.Media.Control, ContentType=WindowsRuntime", true); }
    static object Get(object from, string property) { return from.GetType().GetProperty(property).GetValue(from, null); }
    static object Call(object on, string method) { return on.GetType().GetMethod(method, Type.EmptyTypes).Invoke(on, null); }

    // Waits for one of Windows' own background operations.
    static object Wait(object operation, Type result)
    {
        var tools = System.Reflection.Assembly.Load("System.Runtime.WindowsRuntime, Version=4.0.0.0, Culture=neutral, PublicKeyToken=b77a5c561934e089").GetType("System.WindowsRuntimeSystemExtensions", true);
        var asTask = tools.GetMethods().First(m => m.Name == "AsTask" && m.GetParameters().Length == 1 && m.GetParameters()[0].ParameterType.Name == "IAsyncOperation`1");
        var task = (Task)asTask.MakeGenericMethod(result).Invoke(null, new[] { operation });
        if (!task.Wait(4000)) throw new TimeoutException("Windows took too long to answer");
        return task.GetType().GetProperty("Result").GetValue(task, null);
    }

    static object Session()
    {
        var manager = Find("SessionManager");
        return Call(Wait(manager.GetMethod("RequestAsync").Invoke(null, null), manager), "GetCurrentSession");
    }

    static void Watch()
    {
        int misses = 0;
        while (wanted && misses < 5)
        {
            try { Now = Look(); misses = 0; Failed = false; }
            catch (Exception ex) { if (misses++ == 0) Program.Log("Now playing: " + ex.GetBaseException().Message); }
            Thread.Sleep(1000);
        }
        Failed = misses > 0;
        Now = new Song();
        Interlocked.Exchange(ref running, 0);
    }

    static Song Look()
    {
        var session = Session();
        if (session == null) return new Song();
        var about = Wait(Call(session, "TryGetMediaPropertiesAsync"), Find("SessionMediaProperties"));
        var song = new Song { Title = (string)Get(about, "Title") ?? "", Artist = (string)Get(about, "Artist") ?? "", Playing = Get(Call(session, "GetPlaybackInfo"), "PlaybackStatus").ToString() == "Playing" };
        var line = Call(session, "GetTimelineProperties");
        song.Position = ((TimeSpan)Get(line, "Position")).TotalSeconds;
        song.Length = ((TimeSpan)Get(line, "EndTime")).TotalSeconds;
        song.At = ((DateTimeOffset)Get(line, "LastUpdatedTime")).UtcDateTime;
        return song;
    }

    // From 0 to 1. Apps only report now and then, so it counts on from the last report.
    public static double Part(Song s, DateTime utcNow)
    {
        if (s.Length <= 0) return 0;
        double at = s.Position + (s.Playing && s.At.Year > 2000 ? (utcNow - s.At).TotalSeconds : 0);
        return Math.Max(0, Math.Min(1, at / s.Length));
    }

    // Presses the music app's own button. what is TogglePlayPause, SkipNext or SkipPrevious.
    public static void Press(string what)
    {
        ThreadPool.QueueUserWorkItem(_ =>
        {
            try { var session = Session(); if (session != null) Wait(Call(session, "Try" + what + "Async"), typeof(bool)); }
            catch (Exception ex) { Program.Log("Music button: " + ex.GetBaseException().Message); }
        });
    }
}

// Cursor pictures, all drawn on a 64 by 64 grid.
static class Pointers
{
    public const int Default = -1, Upload = 7;
    public static readonly string[] Names = { "Arrow", "Dot", "Ring", "Cross", "Diamond", "Star", "Mango" };
    public static readonly int[] Sizes = { 16, 22, 30, 42 };

    static void Shape(Graphics g, GraphicsPath p, Color fill)
    {
        using (var pen = new Pen(Color.FromArgb(235, 16, 18, 24), 7) { LineJoin = LineJoin.Round }) g.DrawPath(pen, p);
        using (var b = new SolidBrush(fill)) g.FillPath(b, p);
    }
    static GraphicsPath Poly(params float[] xy)
    {
        var p = new GraphicsPath();
        p.AddPolygon(Enumerable.Range(0, xy.Length / 2).Select(i => new PointF(xy[i * 2], xy[i * 2 + 1])).ToArray());
        return p;
    }

    public static void Draw(Graphics g, int which, Color accent)
    {
        var p = new GraphicsPath();
        if (which == 0) p = Poly(6, 5, 6, 53, 19, 42, 48, 42);
        else if (which == 1) p.AddEllipse(20, 20, 24, 24);
        else if (which == 2) { p.AddEllipse(8, 8, 48, 48); p.AddEllipse(17, 17, 30, 30); }
        else if (which == 3) p = Poly(28, 8, 36, 8, 36, 28, 56, 28, 56, 36, 36, 36, 36, 56, 28, 56, 28, 36, 8, 36, 8, 28, 28, 28);
        else if (which == 4) p = Poly(32, 8, 54, 32, 32, 56, 10, 32);
        else if (which == 5) p.AddPolygon(Enumerable.Range(0, 10).Select(i =>
            { double a = Math.PI * (i / 5.0 - 0.5), d = i % 2 == 0 ? 27 : 12; return new PointF((float)(32 + d * Math.Cos(a)), (float)(33 + d * Math.Sin(a))); }).ToArray());
        else
        {
            using (var leaf = Poly(33, 18, 44, 5, 56, 8, 48, 18)) Shape(g, leaf, Color.FromArgb(94, 186, 92));
            p.AddBezier(32, 16, 58, 10, 62, 48, 32, 57); p.AddBezier(32, 57, 2, 50, 6, 14, 32, 16);
            Shape(g, p, Color.FromArgb(255, 182, 39));
            using (var b = new SolidBrush(Color.FromArgb(120, 255, 110, 80))) g.FillEllipse(b, 34, 28, 16, 18);
            p.Dispose();
            return;
        }
        Shape(g, p, accent);
        p.Dispose();
    }

    // The part of the picture that points at things.
    public static PointF Tip(int which, bool uploadAtCorner) { return which == 0 ? new PointF(6, 5) : which == Upload && uploadAtCorner ? new PointF(0, 0) : new PointF(32, 32); }

    // Keeps the picture's shape. In the corner if that is what points, otherwise in the middle.
    public static void DrawUpload(Graphics g, Image img, bool corner)
    {
        float k = 64f / Math.Max(img.Width, img.Height), w = img.Width * k, h = img.Height * k;
        g.InterpolationMode = InterpolationMode.HighQualityBicubic;
        g.DrawImage(img, corner ? 0 : (64 - w) / 2, corner ? 0 : (64 - h) / 2, w, h);
    }

    // Any picture Windows can open, as a PNG no bigger than 256 pixels.
    public static byte[] Import(string file)
    {
        using (var img = Image.FromStream(new MemoryStream(File.ReadAllBytes(file))))
        {
            float k = Math.Min(1, 256f / Math.Max(img.Width, img.Height));
            using (var small = new Bitmap(Math.Max(1, (int)(img.Width * k)), Math.Max(1, (int)(img.Height * k)), PixelFormat.Format32bppArgb))
            using (var ms = new MemoryStream())
            {
                using (var g = Graphics.FromImage(small)) { g.InterpolationMode = InterpolationMode.HighQualityBicubic; g.DrawImage(img, 0, 0, small.Width, small.Height); }
                small.Save(ms, ImageFormat.Png);
                return ms.ToArray();
            }
        }
    }
}

// Tells whether Roblox chat is open from its button in the top bar, which is filled in while chat is open and an outline while it is not.
static class Chat
{
    // Where to look, in pixels at 100% scale from the top left of the game.
    public static readonly RectangleF Area = new RectangleF(86, 25, 56, 18);
    static readonly PointF[] MenuLines = { new PointF(93, 28), new PointF(93, 33.7f), new PointF(93, 40) }, MenuGaps = { new PointF(93, 31), new PointF(93, 37) };
    static readonly PointF[] Inside = { new PointF(132, 28), new PointF(136, 28), new PointF(132, 31), new PointF(132, 34.5f), new PointF(132, 36.7f), new PointF(136.7f, 37) };

    static Point At(PointF p, float scale) { return new Point((int)((p.X - Area.X) * scale), (int)((p.Y - Area.Y) * scale)); }

    public static bool Blocked(float scale, Rectangle covered)
    {
        return MenuLines.Concat(MenuGaps).Any(p => covered.Contains(At(p, scale))) || Inside.All(p => covered.Contains(At(p, scale)));
    }

    // The picture's corner is at Area's corner. Covered is where Cito's own cursor is in it. Null means the cursor is in the way.
    // shortcut: a mod parked right on top of the button blocks the view, so mods stay on; leave the button out of the drag area if anyone hits it.
    public static bool? IsOpen(Bitmap pic, float scale, Rectangle covered)
    {
        if (Blocked(scale, covered)) return null;
        Func<PointF, Point> at = p => At(p, scale);
        Func<PointF, int, int> light = (p, dy) => { var q = at(p); var c = pic.GetPixel(q.X, Math.Max(0, Math.Min(pic.Height - 1, q.Y + dy))); return Math.Max(c.R, Math.Max(c.G, c.B)); };
        int line = MenuLines.Min(p => Enumerable.Range(-1, 3).Max(dy => light(p, dy))), gap = MenuGaps.Max(p => light(p, 0));
        if (line < gap + 60) return false; // no top bar here
        return Inside.Where(p => !covered.Contains(at(p))).All(p => light(p, 0) > (line + gap) / 2);
    }
}

// Works out where a dragged mod lines up with the others. It handles one direction at a time.
static class Snap
{
    // others holds start and end pairs. guide is where to draw the line, or -1 for no line.
    public static int Find(int start, int size, List<int[]> others, int areaStart, int areaEnd, int margin, int gap, int reach, out int guide)
    {
        int best = start, distance = reach + 1, line = int.MinValue;
        Action<int, int> attempt = (to, at) => { if (Math.Abs(to - start) < distance) { distance = Math.Abs(to - start); best = to; line = at; } };
        foreach (var o in others)
        {
            attempt(o[0], o[0]);                                         // same left or top edge
            attempt(o[1] - size, o[1]);                                  // same right or bottom edge
            attempt(o[1] + gap, o[1] + gap / 2);                         // just after it
            attempt(o[0] - gap - size, o[0] - gap / 2);                  // just before it
            attempt((o[0] + o[1] - size) / 2, (o[0] + o[1]) / 2);        // same middle
        }
        attempt(areaStart + margin, areaStart + margin);
        attempt(areaEnd - margin - size, areaEnd - margin);
        attempt((areaStart + areaEnd - size) / 2, (areaStart + areaEnd) / 2);
        guide = line;
        return Math.Max(areaStart, Math.Min(best, areaEnd - size)); // never off the game
    }
}

// A window of the edit mode. Keys work whichever of them has the focus.
class EditForm : Form
{
    public Func<Keys, bool> Key;
    public bool Pinned; // stays under the mods when clicked
    public EditForm()
    {
        FormBorderStyle = FormBorderStyle.None; StartPosition = FormStartPosition.Manual; ShowInTaskbar = false; DoubleBuffered = true;
        AutoScaleMode = AutoScaleMode.None; Text = "Cito edit mode";
    }
    protected override CreateParams CreateParams { get { var p = base.CreateParams; p.ExStyle |= 0x88; return p; } } // topmost, not in Alt+Tab
    protected override bool ProcessCmdKey(ref Message m, Keys k) { return Key(k) || base.ProcessCmdKey(ref m, k); }
    protected override void WndProc(ref Message m)
    {
        if (m.Msg == 0x46 && Pinned) // about to move: keep the place in the stack
        {
            int flags = IntPtr.Size * 2 + 16;
            Marshal.WriteInt32(m.LParam, flags, Marshal.ReadInt32(m.LParam, flags) | 4);
        }
        base.WndProc(ref m);
    }
}

// One small see-through window per mod. Clicks pass through it unless you are moving mods.
class Overlay : Form
{
    readonly Mod mod;
    float scale;
    readonly Action moved;
    public Func<Color> Accent;
    public Func<Mod, Point, Point> Drag; // where a mod lands when the mouse drags it to a spot
    string drawn;
    Point placed;
    bool editing;
    Point grab;

    public Overlay(Mod mod, float scale, Action moved)
    {
        this.mod = mod; this.scale = scale; this.moved = moved;
        FormBorderStyle = FormBorderStyle.None;
        StartPosition = FormStartPosition.Manual;
        ShowInTaskbar = false;
        Text = "Cito " + mod.Name;
        Bounds = new Rectangle(mod.Pos, PixelSize);
    }

    public Size PixelSize { get { return new Size((int)(mod.Size.Width * scale), (int)(mod.Size.Height * scale)); } }
    protected override bool ShowWithoutActivation { get { return true; } }
    protected override CreateParams CreateParams
    {
        get
        {
            var p = base.CreateParams;
            p.ExStyle |= 0x80000 | 0x20 | 0x80 | 0x08000000 | 0x8; // layered, click-through, tool window, no-activate, topmost
            return p;
        }
    }

    public void Refresh(bool edit)
    {
        if (edit != editing)
        {
            editing = edit;
            int ex = Native.GetWindowLong(Handle, -20);
            Native.SetWindowLong(Handle, -20, edit && !mod.Centered ? ex & ~0x20 : ex | 0x20);
            Cursor = edit ? Cursors.SizeAll : Cursors.Default;
        }
        var state = mod.State() + "|" + edit + mod.Selected;
        if (state != drawn) { drawn = state; Paint(); }
        else if (placed != mod.Pos) Native.SetWindowPos(Handle, new IntPtr(-1), mod.Pos.X, mod.Pos.Y, 0, 0, 0x11); // moving is much cheaper than drawing again
        placed = mod.Pos;
    }

    public void Redraw(float newScale) { scale = newScale; drawn = null; }

    new void Paint()
    {
        var px = PixelSize;
        using (var bmp = new Bitmap(px.Width, px.Height, PixelFormat.Format32bppArgb))
        {
            using (var g = Graphics.FromImage(bmp))
            {
                g.SmoothingMode = SmoothingMode.AntiAlias;
                g.TextRenderingHint = TextRenderingHint.AntiAlias;
                g.ScaleTransform(scale, scale);
                if (editing && !mod.Centered)
                {
                    using (var path = Ui.Round(new RectangleF(1, 1, mod.Size.Width - 2, mod.Size.Height - 2), 15))
                    using (var b = new SolidBrush(Color.FromArgb(70, 255, 255, 255))) using (var pen = new Pen(mod.Selected ? Accent() : Color.White, mod.Selected ? 3 : 1.5f)) { g.FillPath(b, path); g.DrawPath(pen, path); }
                }
                mod.Draw(g);
            }
            IntPtr screen = Native.GetDC(IntPtr.Zero), dc = Native.CreateCompatibleDC(screen);
            IntPtr hbmp = bmp.GetHbitmap(Color.FromArgb(0)), old = Native.SelectObject(dc, hbmp);
            var pos = new Native.POINT { X = mod.Pos.X, Y = mod.Pos.Y };
            var size = new Native.SIZE { W = px.Width, H = px.Height };
            var zero = new Native.POINT();
            var blend = new Native.BLEND { Alpha = 255, Format = 1 };
            Native.UpdateLayeredWindow(Handle, IntPtr.Zero, ref pos, ref size, dc, ref zero, 0, ref blend, 2);
            Native.SelectObject(dc, old);
            Native.DeleteObject(hbmp);
            Native.DeleteDC(dc);
            Native.ReleaseDC(IntPtr.Zero, screen);
        }
    }

    protected override void OnMouseDown(MouseEventArgs e) { grab = e.Location; if (editing) Drag(mod, mod.Pos); }
    protected override void OnMouseMove(MouseEventArgs e)
    {
        if (!editing || e.Button != MouseButtons.Left) return;
        mod.Pos = Drag(mod, new Point(Cursor.Position.X - grab.X, Cursor.Position.Y - grab.Y));
        Refresh(true);
    }
    protected override void OnMouseUp(MouseEventArgs e) { if (editing) moved(); }
}

// A checkbox drawn as an on/off switch, so Tab and Space still work.
class Switch : CheckBox
{
    public Func<Color> Accent;
    public string Info;
    public float S;
    public bool Small; // only the switch itself, for on top of a card
    public Color Under = Ui.Panel;
    // The same fix as in RoundButton: a click counts even under another app's see-through overlay.
    bool press, clicked;
    protected override void OnClick(EventArgs e) { clicked = true; base.OnClick(e); }
    protected override void OnMouseDown(MouseEventArgs e) { press = e.Button == MouseButtons.Left; base.OnMouseDown(e); }
    protected override void OnMouseUp(MouseEventArgs e)
    {
        bool mine = press && e.Button == MouseButtons.Left && ClientRectangle.Contains(e.Location);
        press = clicked = false;
        base.OnMouseUp(e);
        if (mine && !clicked && !IsDisposed) OnClick(e);
    }
    public Switch() { SetStyle(ControlStyles.UserPaint | ControlStyles.AllPaintingInWmPaint | ControlStyles.OptimizedDoubleBuffer, true); }
    protected override void OnPaint(PaintEventArgs e)
    {
        var g = e.Graphics;
        g.Clear(Small ? Under : Ui.Bg);
        g.SmoothingMode = SmoothingMode.AntiAlias;
        if (!Small)
        {
            Ui.Box(g, new RectangleF(0, 0, Width, Height), 14 * S, Ui.Panel, Focused && ShowFocusCues ? Color.White : Ui.Line, S);
            TextRenderer.DrawText(g, Text, Ui.Bold, new Point((int)(14 * S), (int)(9 * S)), Ui.Ink, Ui.Panel);
            TextRenderer.DrawText(g, Info, Ui.Small, new Point((int)(14 * S), (int)(29 * S)), Ui.Dim, Ui.Panel);
        }
        var r = new RectangleF(Width - (Small ? 44 : 54) * S, (Height - 22 * S) / 2, 42 * S, 22 * S);
        using (var b = new SolidBrush(Checked ? Accent() : Ui.Off)) using (var path = Ui.Round(r, 11 * S)) using (var pen = new Pen(Color.White, 1.5f * S)) { g.FillPath(b, path); if (Small && Focused && ShowFocusCues) g.DrawPath(pen, path); }
        float d = 16 * S;
        using (var b = new SolidBrush(Checked ? Ui.Bg : Ui.Ink))
            g.FillEllipse(b, Checked ? r.Right - d - 3 * S : r.X + 3 * S, r.Y + 3 * S, d, d);
    }
}

class RoundButton : Button
{
    public float S;
    protected bool hover, press;
    public RoundButton() { SetStyle(ControlStyles.UserPaint | ControlStyles.AllPaintingInWmPaint | ControlStyles.OptimizedDoubleBuffer, true); }
    protected override void OnMouseEnter(EventArgs e) { hover = true; Invalidate(); base.OnMouseEnter(e); }
    protected override void OnMouseLeave(EventArgs e) { hover = press = false; Invalidate(); base.OnMouseLeave(e); }
    protected override void OnMouseDown(MouseEventArgs e) { press = true; Invalidate(); base.OnMouseDown(e); }
    // Windows Forms drops a click when a see-through window, such as another app's overlay, is on top. This makes it count anyway.
    bool clicked;
    protected override void OnClick(EventArgs e) { clicked = true; base.OnClick(e); }
    protected override void OnMouseUp(MouseEventArgs e)
    {
        bool mine = press && e.Button == MouseButtons.Left && ClientRectangle.Contains(e.Location);
        press = clicked = false;
        Invalidate();
        base.OnMouseUp(e);
        if (mine && !clicked && !IsDisposed) OnClick(e);
    }
    protected override void OnPaint(PaintEventArgs e)
    {
        e.Graphics.Clear(Parent.BackColor);
        var back = !Enabled ? Ui.Panel : press ? ControlPaint.Dark(BackColor, 0.02f) : hover ? ControlPaint.Light(BackColor, 0.25f) : BackColor;
        Ui.Box(e.Graphics, new RectangleF(0, 0, Width, Height), 12 * S, back, Focused && ShowFocusCues ? Color.White : BackColor == Ui.Panel ? Ui.Line : back, S);
        TextRenderer.DrawText(e.Graphics, Text, Font, ClientRectangle, Enabled ? ForeColor : Ui.Dim, back,
            TextFormatFlags.HorizontalCenter | TextFormatFlags.VerticalCenter | TextFormatFlags.NoPrefix);
    }
}

// A recently played game: thumbnail, name and when. Clicking it plays the game.
class GameCard : RoundButton
{
    public string When;
    public Image Picture;
    public Func<Color> Accent;
    protected override void OnPaint(PaintEventArgs e)
    {
        var g = e.Graphics;
        g.Clear(Parent.BackColor);
        var back = press ? Ui.Bg : hover ? Ui.Line : Ui.Panel;
        Ui.Box(g, new RectangleF(0, 0, Width, Height), 14 * S, back, Focused && ShowFocusCues ? Color.White : Ui.Line, S);
        float pad = 7 * S, tall = Height - 2 * pad, wide = tall * 16 / 9;
        using (var path = Ui.Round(new RectangleF(pad, pad, wide, tall), 9 * S))
            if (Picture == null) using (var b = new SolidBrush(Accent())) g.FillPath(b, path);
            else using (var b = new TextureBrush(Picture)) { b.TranslateTransform(pad, pad); b.ScaleTransform(wide / Picture.Width, tall / Picture.Height); g.FillPath(b, path); }
        if (Picture == null)
            TextRenderer.DrawText(g, Text.Substring(0, 1).ToUpperInvariant(), Ui.Head, new Rectangle((int)pad, (int)pad, (int)wide, (int)tall), Ui.On(Accent()), Accent(),
                TextFormatFlags.HorizontalCenter | TextFormatFlags.VerticalCenter | TextFormatFlags.NoPrefix);
        int x = (int)(wide + 2.6f * pad), w = Width - x - (int)pad;
        TextRenderer.DrawText(g, Text, Ui.Bold, new Rectangle(x, (int)(13 * S), w, (int)(20 * S)), Ui.Ink, back, TextFormatFlags.EndEllipsis | TextFormatFlags.NoPrefix);
        TextRenderer.DrawText(g, When, Ui.Small, new Rectangle(x, (int)(35 * S), w, (int)(18 * S)), Ui.Dim, back, TextFormatFlags.EndEllipsis | TextFormatFlags.NoPrefix);
    }
}

// One mod on the Mods page. Clicking it opens its editor; the on/off switch sits on top of its bottom right corner.
class ModCard : RoundButton
{
    public Mod Mod;
    public Func<Color> Accent;
    protected override void OnPaint(PaintEventArgs e)
    {
        var g = e.Graphics;
        g.Clear(Parent.BackColor);
        Ui.Box(g, new RectangleF(0, 0, Width, Height), 14 * S, Ui.Panel, Focused && ShowFocusCues ? Color.White : hover ? Accent() : Ui.Line, S);
        Ui.Box(g, new RectangleF(12 * S, 12 * S, 36 * S, 36 * S), 11 * S, Mod.On ? Accent() : Ui.Line, Mod.On ? Accent() : Ui.Line, S);
        var old = g.Save();
        g.TranslateTransform(20 * S, 20 * S);
        g.ScaleTransform(S, S);
        using (var pen = new Pen(Mod.On ? Ui.On(Accent()) : Ui.Dim, 1.8f) { LineJoin = LineJoin.Round, StartCap = LineCap.Round, EndCap = LineCap.Round }) Mod.Icon(g, pen);
        g.Restore(old);
        TextRenderer.DrawText(g, Mod.Name, Ui.Bold, new Rectangle((int)(57 * S), (int)(12 * S), (int)(Width - 62 * S), (int)(20 * S)), Ui.Ink, Ui.Panel, TextFormatFlags.EndEllipsis | TextFormatFlags.NoPrefix);
        TextRenderer.DrawText(g, Mod.Info, Ui.Small, new Rectangle((int)(57 * S), (int)(33 * S), (int)(Width - 62 * S), (int)(18 * S)), Ui.Dim, Ui.Panel, TextFormatFlags.EndEllipsis | TextFormatFlags.NoPrefix);
        // The Edit button: a pencil and a word. It lights up with the card, because the whole card is the button.
        var back = hover ? Accent() : Ui.Line;
        var ink = hover ? Ui.On(Accent()) : Ui.Ink;
        Ui.Box(g, new RectangleF(58 * S, 54 * S, 64 * S, 24 * S), 12 * S, back, back, S);
        old = g.Save();
        g.TranslateTransform(69 * S, 60 * S);
        g.ScaleTransform(S, S);
        using (var pen = new Pen(ink, 1.4f) { LineJoin = LineJoin.Round, StartCap = LineCap.Round, EndCap = LineCap.Round })
        {
            g.DrawPolygon(pen, new[] { new PointF(1, 11), new PointF(1.8f, 7.8f), new PointF(8.6f, 1), new PointF(11, 3.4f), new PointF(4.2f, 10.2f) });
            g.DrawLine(pen, 7, 2.6f, 9.4f, 5);
        }
        g.Restore(old);
        TextRenderer.DrawText(g, "Edit", Ui.Small, new Rectangle((int)(84 * S), (int)(54 * S), (int)(34 * S), (int)(24 * S)), ink, back, TextFormatFlags.VerticalCenter | TextFormatFlags.NoPrefix);
    }
}

// One search result. Its buttons are ordinary controls on top.
class FoundCard : Panel
{
    public Found Game;
    public float S;
    public FoundCard() { DoubleBuffered = true; BackColor = Ui.Panel; }
    protected override void OnPaint(PaintEventArgs e)
    {
        var g = e.Graphics;
        g.Clear(Parent.BackColor);
        Ui.Box(g, new RectangleF(0, 0, Width, Height), 14 * S, Ui.Panel, Ui.Line, S);
        float side = Height - 16 * S;
        using (var path = Ui.Round(new RectangleF(8 * S, 8 * S, side, side), 11 * S))
            if (Game.Picture == null) using (var b = new SolidBrush(Ui.Line)) g.FillPath(b, path);
            else using (var b = new TextureBrush(Game.Picture)) { b.TranslateTransform(8 * S, 8 * S); b.ScaleTransform(side / Game.Picture.Width, side / Game.Picture.Height); g.FillPath(b, path); }
        int x = (int)(side + 18 * S), w = Width - x - (int)(80 * S);
        var flags = TextFormatFlags.EndEllipsis | TextFormatFlags.NoPrefix;
        TextRenderer.DrawText(g, Game.Name, Ui.Bold, new Rectangle(x, (int)(6 * S), w, (int)(44 * S)), Ui.Ink, Ui.Panel, flags | TextFormatFlags.WordBreak | TextFormatFlags.TextBoxControl);
        TextRenderer.DrawText(g, Game.Stats, Ui.Small, new Rectangle(x, (int)(50 * S), w, (int)(18 * S)), Ui.Dim, Ui.Panel, flags);
    }
}

// A picture to choose, with its name under it. The chosen one gets an accent outline.
class PickTile : RoundButton
{
    public bool Chosen;
    public Func<Color> Accent;
    public Action<Graphics, RectangleF> Picture; // drawn above the name
    protected override void OnPaint(PaintEventArgs e)
    {
        var g = e.Graphics;
        g.Clear(Parent.BackColor);
        var back = hover ? Ui.Line : Ui.Panel;
        Ui.Box(g, new RectangleF(0, 0, Width, Height), 12 * S, back, Chosen ? Accent() : Focused && ShowFocusCues ? Color.White : Ui.Line, Chosen ? 2 * S : S);
        float name = 24 * S;
        Picture(g, new RectangleF(5 * S, 5 * S, Width - 10 * S, Height - name - 6 * S));
        TextRenderer.DrawText(g, Text, Ui.Small, new Rectangle(0, (int)(Height - name - S), Width, (int)name), Chosen ? Ui.Ink : Ui.Dim, back,
            TextFormatFlags.HorizontalCenter | TextFormatFlags.VerticalCenter | TextFormatFlags.EndEllipsis | TextFormatFlags.NoPrefix);
    }
}

// The logo: a C wrapped around a play button. The app icon is drawn with this too.
class Logo : Control
{
    public Func<Color> Accent;
    public Logo() { SetStyle(ControlStyles.UserPaint | ControlStyles.AllPaintingInWmPaint | ControlStyles.OptimizedDoubleBuffer, true); SetStyle(ControlStyles.Selectable, false); }
    protected override void OnPaint(PaintEventArgs e) { e.Graphics.Clear(Parent.BackColor); Draw(e.Graphics, Width - 1, Accent()); }

    public static void Draw(Graphics g, float size, Color accent)
    {
        var old = g.Save();
        g.SmoothingMode = SmoothingMode.AntiAlias;
        g.ScaleTransform(size / 100, size / 100);
        using (var path = Ui.Round(new RectangleF(1, 1, 98, 98), 26)) using (var b = new SolidBrush(accent)) g.FillPath(b, path);
        using (var pen = new Pen(Ui.On(accent), 12) { StartCap = LineCap.Round, EndCap = LineCap.Round }) g.DrawArc(pen, 21, 21, 58, 58, 48, 264);
        var tri = new[] { new PointF(44, 39), new PointF(44, 61), new PointF(63, 50) };
        using (var b = new SolidBrush(Ui.On(accent))) using (var pen = new Pen(b, 6) { LineJoin = LineJoin.Round }) { g.FillPolygon(b, tri); g.DrawPolygon(pen, tri); }
        g.Restore(old);
    }
}

// One entry in the side menu, with a small line icon.
class NavButton : RoundButton
{
    public bool Selected;
    public Func<Color> Accent;
    public Action<Graphics, Pen> Icon; // drawn on a 20 by 20 grid
    protected override void OnPaint(PaintEventArgs e)
    {
        var g = e.Graphics;
        g.Clear(Parent.BackColor);
        var back = Selected ? Ui.Line : hover ? Ui.Panel : Parent.BackColor;
        Ui.Box(g, new RectangleF(0, 0, Width, Height), 12 * S, back, Focused && ShowFocusCues ? Color.White : back, S);
        var old = g.Save();
        g.TranslateTransform(14 * S, (Height - 20 * S) / 2);
        g.ScaleTransform(S, S);
        using (var pen = new Pen(Selected ? Accent() : Ui.Dim, 1.8f) { LineJoin = LineJoin.Round, StartCap = LineCap.Round, EndCap = LineCap.Round }) Icon(g, pen);
        g.Restore(old);
        TextRenderer.DrawText(g, Text, Ui.Bold, new Rectangle((int)(46 * S), 0, Width - (int)(50 * S), Height), Selected || hover ? Ui.Ink : Ui.Dim, back, TextFormatFlags.VerticalCenter | TextFormatFlags.NoPrefix);
    }
}

// A screen of the menu. It paints the rounded boxes behind plain Windows text boxes and lists.
class Page : Panel
{
    public readonly Dictionary<Control, int> Boxes = new Dictionary<Control, int>(); // control -> padding
    public float S;
    public Func<Color> Accent;
    public Page() { DoubleBuffered = true; ResizeRedraw = true; }
    protected override void OnPaint(PaintEventArgs e)
    {
        foreach (var b in Boxes)
        {
            var r = RectangleF.Inflate(b.Key.Bounds, b.Value + (b.Key is TextBox ? 5 * S : 0), b.Value);
            Ui.Box(e.Graphics, r, 12 * S, Ui.Panel, b.Key.Focused && b.Key is TextBox ? Accent() : Ui.Line, S);
        }
        base.OnPaint(e); // runs Paint handlers
    }
}

class Avatar : Control
{
    public Image Picture;
    public Func<Color> Accent;
    public Avatar() { SetStyle(ControlStyles.UserPaint | ControlStyles.AllPaintingInWmPaint | ControlStyles.OptimizedDoubleBuffer, true); SetStyle(ControlStyles.Selectable, false); }
    protected override void OnPaint(PaintEventArgs e)
    {
        var g = e.Graphics;
        g.Clear(Parent.BackColor);
        g.SmoothingMode = SmoothingMode.AntiAlias;
        Draw(g, new RectangleF(0.5f, 0.5f, Width - 2, Height - 2), Picture, Text, Accent());
    }

    // A round picture, or the first letter of the name on the accent color.
    public static void Draw(Graphics g, RectangleF r, Image picture, string name, Color accent)
    {
        using (var b = new SolidBrush(picture == null ? accent : Ui.Off)) g.FillEllipse(b, r);
        if (picture != null)
            using (var b = new TextureBrush(picture)) { b.TranslateTransform(r.X, r.Y); b.ScaleTransform(r.Width / picture.Width, r.Height / picture.Height); g.FillEllipse(b, r); }
        else if (name != "")
            TextRenderer.DrawText(g, name.Substring(0, 1).ToUpperInvariant(), Ui.Bold, Rectangle.Round(r), Ui.On(accent), accent, TextFormatFlags.HorizontalCenter | TextFormatFlags.VerticalCenter | TextFormatFlags.NoPrefix);
    }
}

// The color square (saturation across, brightness down) or, with Bar set, the rainbow hue bar. Drag, or use the arrow keys.
class ColorField : Control
{
    // Colors stop at 40% brightness, because darker ones vanish on the dark menu.
    public const float MinV = 0.4f;
    public bool Bar;
    public float S, Hue, Sat = 1, Val = 1;
    public Action Picked;
    public ColorField()
    {
        SetStyle(ControlStyles.UserPaint | ControlStyles.AllPaintingInWmPaint | ControlStyles.OptimizedDoubleBuffer | ControlStyles.Selectable, true);
        TabStop = true;
    }

    public static Color FromHsv(float h, float s, float v)
    {
        Func<int, int> f = n => { float k = (n + h / 60) % 6; return (int)Math.Round(255 * (v - v * s * Math.Max(0, Math.Min(1, Math.Min(k, 4 - k))))); };
        return Color.FromArgb(f(5), f(3), f(1));
    }
    public void Set(Color c)
    {
        float max = Math.Max(c.R, Math.Max(c.G, c.B)), min = Math.Min(c.R, Math.Min(c.G, c.B));
        if (max > min) Hue = c.GetHue(); // grays keep the hue they had
        Sat = max == 0 ? 0 : (max - min) / max;
        Val = Math.Max(MinV, max / 255);
        Invalidate();
    }

    static float Clamp(float x) { return Math.Max(0, Math.Min(1, x)); }
    float Pad { get { return Bar ? Height / 2f : 14 * S; } } // keeps the round handle inside
    void Pick(float x, float y)
    {
        if (Bar) Hue = Clamp(x) * 359.9f;
        else { Sat = Clamp(x); Val = 1 - Clamp(y) * (1 - MinV); }
        Invalidate();
        Picked();
    }
    float X { get { return Bar ? Hue / 359.9f : Sat; } }
    float Y { get { return Bar ? 0.5f : (1 - Val) / (1 - MinV); } }

    void Mouse(MouseEventArgs e) { if (e.Button == MouseButtons.Left) Pick((e.X - Pad) / (Width - 2 * Pad), (e.Y - Pad) / Math.Max(1, Height - 2 * Pad)); }
    protected override void OnMouseDown(MouseEventArgs e) { Focus(); Mouse(e); }
    protected override void OnMouseMove(MouseEventArgs e) { Mouse(e); }
    protected override bool IsInputKey(Keys k) { return k == Keys.Left || k == Keys.Right || k == Keys.Up || k == Keys.Down || base.IsInputKey(k); }
    protected override void OnKeyDown(KeyEventArgs e)
    {
        int dx = e.KeyCode == Keys.Right ? 1 : e.KeyCode == Keys.Left ? -1 : 0, dy = e.KeyCode == Keys.Down ? 1 : e.KeyCode == Keys.Up ? -1 : 0;
        if (dx != 0 || dy != 0) Pick(X + dx * 0.02f, Y + dy * 0.02f);
        base.OnKeyDown(e);
    }
    protected override void OnGotFocus(EventArgs e) { Invalidate(); base.OnGotFocus(e); }
    protected override void OnLostFocus(EventArgs e) { Invalidate(); base.OnLostFocus(e); }

    protected override void OnPaint(PaintEventArgs e)
    {
        var g = e.Graphics;
        g.Clear(Ui.Bg);
        g.SmoothingMode = SmoothingMode.AntiAlias;
        var r = new RectangleF(1, 1, Width - 3, Height - 3);
        var full = new Rectangle(-1, -1, Width + 2, Height + 2); // bigger than the shape, so gradients don't wrap at the edges
        using (var path = Ui.Round(r, Bar ? r.Height / 2 : 22 * S))
        {
            if (Bar)
                using (var b = new LinearGradientBrush(full, Color.Red, Color.Red, 0f))
                {
                    float p = Pad / Width;
                    var stops = Enumerable.Range(0, 7).ToArray();
                    b.InterpolationColors = new ColorBlend
                    {
                        Colors = new[] { Color.Red }.Concat(stops.Select(i => FromHsv(i * 60 % 360, 1, 1))).Concat(new[] { Color.Red }).ToArray(),
                        Positions = new[] { 0f }.Concat(stops.Select(i => p + (1 - 2 * p) * i / 6)).Concat(new[] { 1f }).ToArray()
                    };
                    g.FillPath(b, path);
                }
            else
            {
                using (var b = new SolidBrush(FromHsv(Hue, 1, 1))) g.FillPath(b, path);
                using (var b = new LinearGradientBrush(full, Color.White, Color.FromArgb(0, Color.White), 0f)) g.FillPath(b, path);
                using (var b = new LinearGradientBrush(full, Color.FromArgb(0, Color.Black), Color.FromArgb((int)(255 * (1 - MinV)), Color.Black), 90f)) g.FillPath(b, path);
            }
            if (Focused) using (var pen = new Pen(Color.White, 2 * S)) g.DrawPath(pen, path);
        }
        float d = Bar ? Height - 8 * S : 24 * S, cx = Pad + X * (Width - 2 * Pad), cy = Bar ? Height / 2f - 0.5f : Pad + Y * (Height - 2 * Pad);
        using (var b = new SolidBrush(Bar ? FromHsv(Hue, 1, 1) : FromHsv(Hue, Sat, Val))) g.FillEllipse(b, cx - d / 2, cy - d / 2, d, d);
        using (var pen = new Pen(Color.FromArgb(110, 0, 0, 0), 5 * S)) g.DrawEllipse(pen, cx - d / 2, cy - d / 2, d, d);
        using (var pen = new Pen(Color.White, 3 * S)) g.DrawEllipse(pen, cx - d / 2, cy - d / 2, d, d);
    }
}

static class Ui
{
    public static readonly Color Side = Color.FromArgb(17, 19, 24), Bg = Color.FromArgb(22, 24, 30), Panel = Color.FromArgb(30, 33, 41), Line = Color.FromArgb(45, 49, 60), Off = Color.FromArgb(76, 82, 98),
        Ink = Color.FromArgb(240, 241, 245), Dim = Color.FromArgb(168, 174, 190);
    public static Font Title, Head, Bold, Body, Small;
    public static Font Px(float size, FontStyle style) { return new Font("Segoe UI", size, style, GraphicsUnit.Pixel); }
    public static GraphicsPath Round(RectangleF r, float rad)
    {
        var p = new GraphicsPath();
        float d = rad * 2;
        p.AddArc(r.X, r.Y, d, d, 180, 90);
        p.AddArc(r.Right - d, r.Y, d, d, 270, 90);
        p.AddArc(r.Right - d, r.Bottom - d, d, d, 0, 90);
        p.AddArc(r.X, r.Bottom - d, d, d, 90, 90);
        p.CloseFigure();
        return p;
    }
    public static void Box(Graphics g, RectangleF r, float rad, Color fill, Color line, float width)
    {
        g.SmoothingMode = SmoothingMode.AntiAlias;
        r.Inflate(-width, -width);
        using (var path = Round(r, Math.Min(rad, r.Height / 2))) using (var b = new SolidBrush(fill)) using (var pen = new Pen(line, width)) { g.FillPath(b, path); g.DrawPath(pen, path); }
    }
    // Black or white text, whichever reads better on the chosen color.
    public static Color On(Color c) { return c.R * 0.299 + c.G * 0.587 + c.B * 0.114 > 140 ? Bg : Color.White; }
}

class MainForm : Form
{
    readonly float S;
    readonly List<Game> games = new List<Game>();
    readonly List<Mod> mods;
    readonly Prefs prefs = new Prefs();
    Color accent { get { return prefs.Accent; } }

    ListBox list;
    TextBox link, title, username;
    Label status, accountNote, recentNote;
    ColorField square, hue;
    TextBox hex;
    Panel preview;
    bool settingHex;
    readonly List<GameCard> cards = new List<GameCard>();
    Page side, foot, home, modsPage, shadersPage, cursorPage, look, friendsPage, account, searchPage, page; // page is the one Put adds to
    NavButton navHome, navSearch, navMods, navShaders, navCursor, navLook, navFriends, navAccount;
    ListBox friendList;
    TextBox friendName;
    Label friendNote;
    Button friendAdd;
    Button[] sizes, strengths, pointerSizes, corners;
    PickTile[] lookTiles, pointerTiles, lockTiles;
    readonly Image[] lookPictures = new Image[Shaders.Looks.Length];
    readonly Image[] uploads = new Image[2]; // pointer, shift lock
    Mod shade, pointer, toast;
    string toastText = "";
    DateTime toastUntil;
    Page editPage;
    Mod edited;
    Control editPreview;
    string editDrawn;
    Switch editSwitch;
    readonly List<Action> editMarks = new List<Action>(); // each shows which choice is picked
    readonly List<Button> profileButtons = new List<Button>();
    int shownPointer = Pointers.Default, uploadCount;
    bool locked;
    volatile bool fastTimer;
    int moveWaiting;
    System.Windows.Forms.Timer ticker;
    readonly HashSet<string> thumbnailsAsked = new HashSet<string>();
    Logo logo;
    Avatar avatar;
    Button addAccount, skipAccount, removeAccount;
    Button play, move;
    bool moving;
    EditForm dim, bar; // edit mode: the dark layer with the guide lines, and the buttons
    Rectangle area;
    DateTime lastInEdit;
    int guideX = int.MinValue, guideY = int.MinValue;

    // Live input state
    static readonly int[] Watched = { 'W', 'A', 'S', 'D', 0x20, 1, 2 };
    readonly Dictionary<int, bool> down = Watched.ToDictionary(k => k, k => false);
    readonly List<DateTime> left = new List<DateTime>(), right = new List<DateTime>();
    bool menuKey, menuTap;
    readonly bool[] heldBefore = new bool[255];
    IntPtr robloxWindow;
    bool chatOpen, chatSeen, chatBusy;
    DateTime chatChecked, chatWatchUntil;
    int chatLooks;
    long chatSlowest, chatTotal;
    string ping = "Ping --", pc = "CPU --";
    bool pinging;
    DateTime nextPing, nextPc;
    long idle, busy;
    readonly int ownPid = Process.GetCurrentProcess().Id;
    int lastPid, robloxPid;
    bool robloxFront, lastIsRoblox, inGame; // Roblox is in front; and it is showing a game; and that session is still going
    DateTime sessionStart;

    int P(float v) { return (int)Math.Round(v * S); }
    float ModScale { get { return S * prefs.Size / 100f; } }
    float ScaleOf(Mod m) { return S * (m.Percent == 0 ? prefs.Size : m.Percent) / 100f; }
    Mod Find(string key) { return mods.Find(m => m.Key == key); }
    Point Home(Mod m) { return new Point(P(24 + m.HomeX * prefs.Size / 100f), P(120 + m.HomeY * prefs.Size / 100f)); }

    public MainForm()
    {
        using (var g = Graphics.FromHwnd(IntPtr.Zero)) S = g.DpiX / 96f;
        Ui.Title = Ui.Px(24 * S, FontStyle.Bold);
        Ui.Head = Ui.Px(18 * S, FontStyle.Bold);
        Ui.Bold = Ui.Px(14 * S, FontStyle.Bold);
        Ui.Body = Ui.Px(14 * S, FontStyle.Regular);
        Ui.Small = Ui.Px(12 * S, FontStyle.Regular);

        mods = new List<Mod> {
            new Mod { Key = "keys", Name = "Keystrokes", Info = "WASD, space and mouse", On = true, HomeY = 0, Size = new Size(160, 204),
                Icon = (g, p) => { g.DrawRectangle(p, 6.5f, 1, 7, 7); g.DrawRectangle(p, 0, 11, 7, 7); g.DrawRectangle(p, 13, 11, 7, 7); },
                State = () => string.Join("", Watched.Select(k => (int)(press[k] * 9))), Draw = DrawKeys },
            new Mod { Key = "cps", Name = "CPS counter", Info = "Clicks per second", On = true, HomeY = 212, Size = new Size(160, 34),
                Icon = (g, p) => { g.DrawArc(p, 4, 1, 12, 12, 180, 180); g.DrawLine(p, 4, 7, 4, 12); g.DrawLine(p, 16, 7, 16, 12); g.DrawArc(p, 4, 6, 12, 12, 0, 180); g.DrawLine(p, 10, 1, 10, 8); g.DrawLine(p, 4, 8, 16, 8); },
                State = CpsText, Draw = g => Pill(g, "cps", CpsText()) },
            new Mod { Key = "record", Name = "CPS record", Info = "Your best, plus a graph", On = true, HomeX = 168, HomeY = 140, Size = new Size(160, 90),
                Icon = (g, p) => { g.DrawLine(p, 5, 2, 15, 2); g.DrawBezier(p, 5, 2, 5, 13, 15, 13, 15, 2); g.DrawLine(p, 10, 11, 10, 17); g.DrawLine(p, 6, 18, 14, 18); g.DrawArc(p, 1, 3, 6, 6, 90, 180); g.DrawArc(p, 13, 3, 6, 6, 270, 180); },
                State = () => prefs.BestCps + ":" + string.Join(",", cpsHistory), Draw = DrawRecord },
            new Mod { Key = "cross", Name = "Crosshair", Info = "In the middle of Roblox", Centered = true, Size = new Size(40, 40),
                Icon = (g, p) => { g.DrawEllipse(p, 3, 3, 14, 14); g.DrawLine(p, 10, 0, 10, 6); g.DrawLine(p, 10, 14, 10, 20); g.DrawLine(p, 0, 10, 6, 10); g.DrawLine(p, 14, 10, 20, 10); },
                State = () => "", Draw = DrawCross },
            new Mod { Key = "playing", Name = "Now playing", Info = "Your song, skip and pause", On = true, HomeX = 168, HomeY = 238, Size = new Size(240, 60),
                Icon = (g, p) => { g.DrawEllipse(p, 1, 13, 6, 5); g.DrawEllipse(p, 12, 11, 6, 5); g.DrawLine(p, 7, 15, 7, 4); g.DrawLine(p, 18, 13, 18, 2); g.DrawLine(p, 7, 4, 18, 2); },
                State = PlayingState, Draw = DrawPlaying },
            new Mod { Key = "time", Name = "Playtime", Info = "Hours per day and game", On = true, HomeX = 168, HomeY = 306, Size = new Size(160, 34),
                Icon = (g, p) => { g.DrawLine(p, 1, 18, 19, 18); g.DrawLine(p, 4, 18, 4, 12); g.DrawLine(p, 10, 18, 10, 4); g.DrawLine(p, 16, 18, 16, 9); },
                State = PlayedText, Draw = g => Pill(g, "time", PlayedText()) },
            new Mod { Key = "shot", Name = "Screenshot key", Info = "One key saves a picture", On = true,
                Icon = (g, p) => { g.DrawRectangle(p, 1, 5, 18, 12); g.DrawEllipse(p, 6.5f, 7.5f, 7, 7); g.DrawLine(p, 6, 5, 8, 2); g.DrawLine(p, 8, 2, 12, 2); g.DrawLine(p, 12, 2, 14, 5); } },
            new Mod { Key = "note", Name = "Sticky note", Info = "Codes, quests, anything", HomeX = 168, HomeY = 42, Size = new Size(200, 90), Back = 3,
                Icon = (g, p) => { g.DrawRectangle(p, 2, 2, 16, 16); g.DrawLine(p, 6, 7, 14, 7); g.DrawLine(p, 6, 12, 11, 12); },
                State = () => prefs.Note, Draw = DrawNote },
            new Mod { Key = "clock", Name = "Clock", Info = "Your computer's time", HomeY = 254, Size = new Size(160, 34),
                Icon = (g, p) => { g.DrawEllipse(p, 1, 1, 18, 18); g.DrawLine(p, 10, 5, 10, 10); g.DrawLine(p, 10, 10, 14, 12); },
                State = ClockText, Draw = g => Pill(g, "clock", ClockText()) },
            new Mod { Key = "timer", Name = "Session timer", Info = "Time since you joined", HomeY = 296, Size = new Size(160, 34),
                Icon = (g, p) => { g.DrawEllipse(p, 2, 4, 16, 15); g.DrawLine(p, 10, 8, 10, 12); g.DrawLine(p, 7, 1, 13, 1); },
                State = TimerText, Draw = g => Pill(g, "timer", TimerText()) },
            new Mod { Key = "fps", Name = "FPS counter", Info = "Real FPS, needs admin", HomeY = 338, Size = new Size(160, 34),
                Icon = (g, p) => { g.DrawArc(p, 1, 3, 18, 18, 180, 180); g.DrawLine(p, 10, 12, 14, 7); g.DrawLine(p, 1, 15, 19, 15); },
                State = Fps.Text, Draw = g => Pill(g, "fps", Fps.Text()) },
            new Mod { Key = "ping", Name = "Internet ping", Info = "Not your server's ping", HomeY = 380, Size = new Size(160, 34),
                Icon = (g, p) => { g.DrawArc(p, 0, 3, 20, 20, 225, 90); g.DrawArc(p, 4, 8, 12, 12, 225, 90); g.DrawEllipse(p, 9, 14, 2, 2); },
                State = () => ping, Draw = g => Pill(g, "ping", ping) },
            new Mod { Key = "pc", Name = "PC usage", Info = "CPU and memory", HomeY = 422, Size = new Size(160, 34),
                Icon = (g, p) => { g.DrawRectangle(p, 1, 2, 18, 12); g.DrawLine(p, 10, 14, 10, 18); g.DrawLine(p, 5, 18, 15, 18); },
                State = () => pc, Draw = g => Pill(g, "pc", pc) },
            new Mod { Key = "battery", Name = "Battery", Info = "For laptops", HomeX = 168, HomeY = 0, Size = new Size(160, 34),
                Icon = (g, p) => { g.DrawRectangle(p, 0, 5, 16, 10); g.DrawLine(p, 19, 8, 19, 12); g.FillRectangle(p.Brush, 3, 8, 7, 4); },
                State = BatteryText, Draw = g => Pill(g, "battery", BatteryText()) },
            new Mod { Key = "shader", Name = "Shaders", Info = "Color, light and shade over your game" }, // has its own page
        };

        foreach (var m in mods) m.Pos = Home(m);
        bool loaded = false;
        try { loaded = Store.Load(games, mods, prefs); } catch (IOException) { } catch (UnauthorizedAccessException) { }
        if (!loaded)
        {
            games.Add(new Game { Id = "189707", Name = "Natural Disaster Survival" });
            games.Add(new Game { Id = "4924922222", Name = "Brookhaven" });
            games.Add(new Game { Id = "192800", Name = "Work at a Pizza Place" });
        }
        foreach (var m in mods.Where(k => k.Draw != null))
        {
            FitSize(m);
            // Bring a mod back if it was saved on a monitor that is gone.
            var box = new Rectangle(m.Pos, new Size(P(m.Size.Width), P(m.Size.Height)));
            if (!m.Centered && !Screen.AllScreens.Any(s => s.WorkingArea.IntersectsWith(box))) m.Pos = Home(m);
            m.Win = new Overlay(m, ScaleOf(m), () => { guideX = guideY = int.MinValue; if (dim != null) dim.Invalidate(); Save(); }) { Drag = DragMod, Accent = () => accent };
        }
        // These two follow Roblox by themselves, so they are not in the list of mods you can move.
        shade = new Mod { Name = "shade", Centered = true, Size = new Size(16, 16),
            State = () => shade.Size + "/" + prefs.Shader + "/" + prefs.Strength, Draw = g => Shaders.Shade(g, shade.Size.Width, shade.Size.Height, prefs.Shader, prefs.Strength) };
        shade.Win = new Overlay(shade, 1, Save);
        pointer = new Mod { Name = "pointer", Centered = true, Size = new Size(64, 64),
            State = () => shownPointer + "/" + pointer.Size + "/" + accent.ToArgb() + "/" + uploadCount + prefs.UploadAtCorner + locked, Draw = DrawPointer };
        pointer.Win = new Overlay(pointer, S, Save);
        toast = new Mod { Name = "toast", Centered = true, Size = new Size(260, 34), State = () => toastText,
            Draw = g => Box(g, toastText, new RectangleF(2, 2, 256, 30), Color.FromArgb(235, Ui.Bg), Color.White, 14) };
        toast.Win = new Overlay(toast, S, Save);
        for (int i = 0; i < 2; i++) uploads[i] = LoadPicture(UploadFile(i));
        BuildUi();
    }

    static string UploadFile(int slot) { return Path.Combine(Path.GetDirectoryName(Store.File), slot == 0 ? "cursor.png" : "cursor-shiftlock.png"); }

    void BuildUi()
    {
        Text = "Cito Client";
        try { Icon = Icon.ExtractAssociatedIcon(Application.ExecutablePath); } catch (Exception) { }
        AutoScaleMode = AutoScaleMode.None;
        ClientSize = new Size(P(960), P(624));
        FormBorderStyle = FormBorderStyle.FixedSingle;
        MaximizeBox = false;
        StartPosition = FormStartPosition.CenterScreen;
        BackColor = Ui.Bg; ForeColor = Ui.Ink; Font = Ui.Body;

        // Docked parts are laid out last to first: side menu, status line, then the page in what is left.
        home = NewPage(DockStyle.Fill); searchPage = NewPage(DockStyle.Fill); modsPage = NewPage(DockStyle.Fill); editPage = NewPage(DockStyle.Fill); shadersPage = NewPage(DockStyle.Fill); cursorPage = NewPage(DockStyle.Fill); look = NewPage(DockStyle.Fill); friendsPage = NewPage(DockStyle.Fill); account = NewPage(DockStyle.Fill);
        foot = NewPage(DockStyle.Bottom); foot.Height = P(48);
        side = NewPage(DockStyle.Left); side.Width = P(200); side.BackColor = Ui.Side;
        BuildSide();
        BuildHome();
        BuildSearch();
        BuildMods();
        BuildShaders();
        BuildCursor();
        BuildLook();
        BuildFriends();
        BuildAccountPage();
        page = foot;
        status = new Label { ForeColor = Ui.Dim, Font = Ui.Small };
        Put(status, 32, 6, 696, 36);

        FillList(0);
        FillRecent();
        ApplyAccent();
        ShowUser();
        ShowAccount(prefs.UserName == "" && !prefs.SkippedAccount);
    }

    Page NewPage(DockStyle dock)
    {
        var p = new Page { BackColor = Ui.Bg, Dock = dock, S = S, Accent = () => accent };
        Controls.Add(p);
        return p;
    }

    void Caption(string text, int x, int y, int w) { Put(new Label { Text = text, Font = Ui.Small, ForeColor = Ui.Dim }, x, y, w, 18); }

    NavButton Nav(string text, int y, Action click, Action<Graphics, Pen> icon)
    {
        var b = new NavButton { Text = text, S = S, Accent = () => accent, Icon = icon };
        b.Click += (s, e) => click();
        Put(b, 12, y, 176, 42);
        return b;
    }

    void BuildSide()
    {
        page = side;
        Put(new Logo { Accent = () => accent }, 18, 20, 38, 38);
        Put(new Label { Text = "Cito Client", Font = Ui.Head }, 64, 18, 130, 24);
        Caption("Version 1.0", 66, 42, 120);
        navHome = Nav("Play", 86, () => ShowPage(home), (g, p) => g.DrawPolygon(p, new[] { new PointF(5, 3), new PointF(5, 17), new PointF(17, 10) }));
        navSearch = Nav("Search", 132, () => ShowPage(searchPage), (g, p) => { g.DrawEllipse(p, 2, 2, 12, 12); g.DrawLine(p, 12.5f, 12.5f, 18, 18); });
        navMods = Nav("Mods", 178, () => ShowPage(modsPage), (g, p) =>
        {
            g.DrawLine(p, 2, 6, 9, 6); g.DrawEllipse(p, 9, 3.5f, 5, 5); g.DrawLine(p, 14, 6, 18, 6);
            g.DrawLine(p, 2, 14, 5, 14); g.DrawEllipse(p, 5, 11.5f, 5, 5); g.DrawLine(p, 10, 14, 18, 14);
        });
        navShaders = Nav("Shaders", 224, () => ShowPage(shadersPage), (g, p) =>
        {
            g.DrawEllipse(p, 6, 6, 8, 8);
            for (int i = 0; i < 8; i++) { double a = i * Math.PI / 4; g.DrawLine(p, 10 + 7 * (float)Math.Cos(a), 10 + 7 * (float)Math.Sin(a), 10 + 9 * (float)Math.Cos(a), 10 + 9 * (float)Math.Sin(a)); }
        });
        navCursor = Nav("Cursor", 270, () => ShowPage(cursorPage), (g, p) => g.DrawPolygon(p, new[] { new PointF(4, 2), new PointF(4, 17), new PointF(8, 13.5f), new PointF(15, 13.5f) }));
        navLook = Nav("Look", 316, () => ShowPage(look), (g, p) => { g.DrawEllipse(p, 2, 2, 16, 16); g.FillPie(p.Brush, 5, 5, 10, 10, 90, 180); });
        navFriends = Nav("Friends", 362, () => ShowPage(friendsPage), (g, p) => { g.DrawEllipse(p, 5, 2, 7, 7); g.DrawArc(p, 1, 12, 15, 12, 185, 170); g.DrawArc(p, 11, 2.5f, 6, 6, 280, 160); g.DrawArc(p, 9, 12, 10, 12, 290, 65); });
        navAccount = Nav("", 566, () => ShowAccount(true), (g, p) => { });
        avatar = new Avatar { Accent = () => accent };
        Put(avatar, 18, 572, 30, 30);
        avatar.BringToFront();
        avatar.Click += (s, e) => ShowAccount(true);
    }

    void BuildHome()
    {
        page = home;
        Put(new Label { Text = "Play", Font = Ui.Title }, 28, 22, 400, 36);
        Caption("Recently played", 32, 70, 300);
        recentNote = new Label { Text = "Nothing yet. Games you start here will show up in this spot.", ForeColor = Ui.Dim };
        Put(recentNote, 32, 100, 696, 24);

        Caption("Your games", 32, 250, 300);
        list = new ListBox { BackColor = Ui.Panel, ForeColor = Ui.Ink, BorderStyle = BorderStyle.None, DrawMode = DrawMode.OwnerDrawFixed, ItemHeight = P(40), IntegralHeight = false, AccessibleName = "Your games" };
        list.DrawItem += DrawGame;
        list.DoubleClick += (s, e) => Play();
        list.KeyDown += (s, e) => { if (e.KeyCode == Keys.Enter) Play(); else if (e.KeyCode == Keys.Delete) RemoveGame(); };
        Put(list, 38, 278, 684, 160, 6);
        play = Btn("Play", Play); play.Font = Ui.Bold; Put(play, 32, 456, 180, 42);
        Put(Btn("Remove", RemoveGame), 222, 456, 110, 42);
        Put(Btn("Search for games", () => ShowPage(searchPage)), 342, 456, 180, 42);

        Caption("Or add a link or place ID", 32, 510, 330);
        link = Box("Game link or place ID"); Put(link, 44, 539, 308, 20, 7);
        Caption("Name (optional)", 374, 510, 200);
        title = Box("Name"); Put(title, 386, 539, 208, 20, 7);
        Put(Btn("Add", AddGame), 616, 532, 112, 34);
    }

    // ---- Search ----
    TextBox searchBox;
    Button searchGo, searchMore;
    Label searchNote;
    List<Found> found = new List<Found>();
    readonly List<FoundCard> foundCards = new List<FoundCard>();
    const int PerPage = 10;
    int foundFrom, searches; // searches: only the answer to the newest one counts

    void BuildSearch()
    {
        page = searchPage;
        Put(new Label { Text = "Search", Font = Ui.Title }, 28, 22, 400, 36);
        searchBox = new TextBox { MaxLength = 50, AccessibleName = "Search Roblox games" };
        searchBox.KeyDown += (s, e) => { if (e.KeyCode == Keys.Enter) { e.SuppressKeyPress = true; SearchGames(); } };
        Style(searchBox); Put(searchBox, 44, 79, 552, 20, 7);
        searchGo = Btn("Search", SearchGames); searchGo.Font = Ui.Bold; Put(searchGo, 616, 72, 112, 34);
        searchNote = new Label { Text = "Type a game's name and press Enter.", ForeColor = Ui.Dim, TextAlign = ContentAlignment.MiddleCenter }; Put(searchNote, 32, 260, 696, 48);
        searchMore = Btn("More games", () => { foundFrom = foundFrom + PerPage < found.Count ? foundFrom + PerPage : 0; ShowFound(); }); Put(searchMore, 588, 22, 140, 38);
        searchMore.Visible = false;
    }

    void SearchGames()
    {
        string text = searchBox.Text.Trim();
        if (text == "") return;
        int mine = ++searches;
        found = new List<Found>(); foundFrom = 0;
        ShowFound();
        searchNote.Text = "Searching...";
        ThreadPool.QueueUserWorkItem(_ =>
        {
            List<Found> got = null;
            try { got = Found.Search(text); } catch (Exception ex) { Program.Log("Search: " + ex.Message); }
            finished.Enqueue(() => { if (mine == searches) SearchDone(text, got); });
        });
    }

    void SearchDone(string text, List<Found> got)
    {
        found = got ?? new List<Found>();
        searchNote.Text = got == null ? "Couldn't reach Roblox. Check your internet and try again." : "Roblox found no games for " + text + ".";
        ShowFound();
    }

    void ShowFound()
    {
        foreach (var c in foundCards) c.Dispose();
        foundCards.Clear();
        searchGo.BackColor = accent; searchGo.ForeColor = Ui.On(accent);
        searchNote.Visible = found.Count == 0;
        searchMore.Visible = found.Count > PerPage;
        searchMore.Text = foundFrom + PerPage < found.Count ? "More games" : "Back to top";
        var shown = found.Skip(foundFrom).Take(PerPage).ToList();
        for (int i = 0; i < shown.Count; i++)
        {
            var f = shown[i];
            var card = new FoundCard { Game = f, S = S };
            page = searchPage;
            Put(card, 32 + i % 2 * 354, 122 + i / 2 * 88, 342, 80);
            page = null; // the next two go on the card
            var go = Btn("Play", () => Play(new Game { Id = f.Id, Name = f.Name }));
            go.Font = Ui.Bold; go.BackColor = accent; go.ForeColor = Ui.On(accent); go.AccessibleName = "Play " + f.Name;
            go.SetBounds(P(266), P(9), P(68), P(29));
            var add = Btn("", () => { });
            add.SetBounds(P(266), P(43), P(68), P(29));
            add.Font = Ui.Small;
            Action mark = () => { bool have = games.Any(k => k.Id == f.Id); add.Text = have ? "Added" : "Add"; add.ForeColor = have ? Ui.Dim : Ui.Ink; add.AccessibleName = (have ? "Remove " : "Add ") + f.Name; };
            add.Click += (s, e) =>
            {
                int at = games.FindIndex(k => k.Id == f.Id);
                if (at < 0) { KeepGame(new Game { Id = f.Id, Name = f.Name }); Say("Added " + f.Name + " to Your games on the Play page."); }
                else { games.RemoveAt(at); FillList(at); Save(); Say("Removed " + f.Name + " from Your games."); }
                mark();
            };
            mark();
            card.Controls.Add(go); card.Controls.Add(add);
            foundCards.Add(card);
        }
        GetIcons(shown.Where(f => f.Picture == null).ToList());
    }

    void GetIcons(List<Found> which)
    {
        if (which.Count == 0) return;
        ThreadPool.QueueUserWorkItem(_ =>
        {
            try
            {
                using (var web = new WebClient())
                {
                    var urls = Found.ParseIcons(web.DownloadString("https://thumbnails.roblox.com/v1/games/icons?universeIds=" + string.Join(",", which.Select(f => f.Universe)) + "&size=150x150&format=Png&isCircular=false"));
                    foreach (var f in which.Where(k => urls.ContainsKey(k.Universe)))
                    {
                        var game = f;
                        var png = web.DownloadData(urls[f.Universe]);
                        finished.Enqueue(() => { game.Picture = new Bitmap(new MemoryStream(png)); foreach (var c in foundCards.Where(k => k.Game == game)) c.Invalidate(); });
                    }
                }
            }
            catch (Exception ex) { Program.Log("Game icons: " + ex.Message); } // the results still work without pictures
        });
    }

    void BuildMods()
    {
        page = modsPage;
        Put(new Label { Text = "Mods", Font = Ui.Title }, 28, 22, 200, 36);
        move = Btn("Move mods", StartMoving); Put(move, 588, 22, 140, 38);
        FillProfiles();
        int i = 0;
        foreach (var m in mods.Where(k => k.Key != "shader"))
        {
            var mod = m;
            int x = 32 + i % 3 * 236, y = 116 + i / 3 * 91;
            AddToggle(mod, x + 168, y + 55, 44, 22, true); // first, so it is on top of the card
            mod.Card = new ModCard { Mod = mod, Text = mod.Name, S = S, Accent = () => accent, AccessibleName = "Edit " + mod.Name, Cursor = Cursors.Hand };
            mod.Card.Click += (s, e) => Edit(mod);
            Put(mod.Card, x, y, 224, 85);
            i++;
        }
    }

    void AddToggle(Mod mod, int x, int y, int w, int h, bool small)
    {
        var sw = new Switch { Text = mod.Name, Info = mod.Info, Checked = mod.On, Accent = () => accent, S = S, Small = small, AccessibleDescription = mod.Info };
        sw.CheckedChanged += (s, e) =>
        {
            mod.On = sw.Checked;
            if (mod.Card != null) mod.Card.Invalidate();
            if (edited == mod) editSwitch.Checked = mod.On;
            if (mod.Key == "fps") { if (!mod.On) Fps.Stop(); else if (!StartFps()) { sw.Checked = false; return; } }
            if (mod.Key == "shader" && mod.On && !Shaders.Start()) { Say("Windows wouldn't turn on the color filter on this PC."); sw.Checked = false; return; }
            Save();
        };
        mod.Toggle = sw;
        Put(sw, x, y, w, h);
    }

    // ---- Profiles ----
    void FillProfiles()
    {
        foreach (var b in profileButtons) b.Dispose();
        profileButtons.Clear();
        page = modsPage;
        int x = 32;
        Action<string, int, Action> add = (text, w, click) => { var b = Btn(text, click); Put(b, x, 68, w, 34); profileButtons.Add(b); x += w + 8; };
        for (int i = 0; i < prefs.Profiles.Count; i++) { int k = i; add(prefs.Profiles[i].Name, 112, () => UseProfile(k)); }
        if (prefs.Profiles.Count < 4) add("New profile", 112, NewProfile);
        x = 616;
        add("Edit profile", 112, EditProfile);
        MarkProfiles();
    }

    void MarkProfiles() { for (int i = 0; i < profileButtons.Count && i < prefs.Profiles.Count; i++) Mark(profileButtons[i], i == prefs.Profile); }

    void NewProfile()
    {
        prefs.Profiles[prefs.Profile].Lines = Store.Setup(mods, prefs);
        prefs.Profiles.Add(new Profile { Name = "Profile " + (prefs.Profiles.Count + 1) });
        prefs.Profile = prefs.Profiles.Count - 1; // starts as a copy of the one you were on
        Save();
        EditProfile();
    }

    void UseProfile(int to)
    {
        if (to == prefs.Profile) return;
        prefs.Profiles[prefs.Profile].Lines = Store.Setup(mods, prefs);
        prefs.Profile = to;
        LoadSetup();
        Say("Switched to " + prefs.Profiles[to].Name + ".");
    }

    void LoadSetup()
    {
        foreach (var line in prefs.Profiles[prefs.Profile].Lines) Store.ReadSetup(line, mods, prefs);
        foreach (var m in mods) { FitSize(m); m.Toggle.Checked = m.On; }
        square.Set(accent); hue.Hue = square.Hue; hue.Invalidate();
        SetHex(accent);
        DrawLooks();
        ApplyAccent();
        Save();
    }

    void EditProfile()
    {
        StartEditor(null);
        Put(new Label { Text = "Profile", Font = Ui.Title }, 132, 22, 400, 36);
        Caption("Name", 32, 84, 200);
        var name = new TextBox { Text = prefs.Profiles[prefs.Profile].Name, MaxLength = 14, AccessibleName = "Profile name" };
        name.TextChanged += (s, e) => { var n = Profile.Clean(name.Text); if (n != "") prefs.Profiles[prefs.Profile].Name = n; };
        name.KeyDown += (s, e) => { if (e.KeyCode == Keys.Enter) { e.SuppressKeyPress = true; BeginInvoke((Action)BackToMods); } };
        Style(name); Put(name, 44, 113, 320, 20, 7);
        Put(new Label { Text = "A profile remembers which mods are on, how they look and where they go, plus your colors, shader and cursor. Changes save to the profile you're on.", ForeColor = Ui.Dim }, 32, 156, 560, 48);
        if (prefs.Profiles.Count > 1) Put(Btn("Delete this profile", DeleteProfile), 32, 218, 180, 38);
        ShowPage(editPage);
        name.SelectAll(); name.Focus();
    }

    void DeleteProfile()
    {
        string name = prefs.Profiles[prefs.Profile].Name;
        if (MessageBox.Show(this, "Delete the profile " + name + "?", "Cito Client", MessageBoxButtons.YesNo) != DialogResult.Yes) return;
        prefs.Profiles.RemoveAt(prefs.Profile);
        prefs.Profile = Math.Max(0, prefs.Profile - 1);
        LoadSetup();
        BeginInvoke((Action)BackToMods); // later, because this runs inside a click on a button of that page
    }

    // ---- Editor for one mod ----
    void BackToMods() { edited = null; FillProfiles(); ShowPage(modsPage); }

    void StartEditor(Mod mod)
    {
        edited = mod;
        editMarks.Clear();
        editPreview = null;
        editPage.Boxes.Clear();
        while (editPage.Controls.Count > 0) editPage.Controls[0].Dispose();
        page = editPage;
        Put(Btn("Back", () => BeginInvoke((Action)BackToMods)), 32, 22, 84, 38);
    }

    int editY; // where the next setting goes
    void Setting(string caption, string[] names, Func<int> get, Action<int> set)
    {
        Caption(caption, 386, editY, 342);
        var buttons = Choices(names, 386, editY + 20, 342, k => { set(k); FitSize(edited); ApplyAccent(); Save(); });
        Action mark = () => { for (int i = 0; i < buttons.Length; i++) Mark(buttons[i], i == get()); };
        editMarks.Add(mark);
        mark();
        editY += 66;
    }

    void Edit(Mod mod)
    {
        StartEditor(mod);
        Put(new Label { Text = mod.Name, Font = Ui.Title }, 132, 22, 420, 36);
        editSwitch = new Switch { Text = mod.Name, Checked = mod.On, Accent = () => accent, S = S, Small = true, Under = Ui.Bg };
        editSwitch.CheckedChanged += (s, e) => mod.Toggle.Checked = editSwitch.Checked;
        Put(editSwitch, 684, 30, 44, 22);

        var preview = new Page { BackColor = Ui.Bg, S = S };
        preview.Paint += (s, e) => DrawEditPreview(e.Graphics, mod, preview.ClientSize);
        editPreview = preview;
        Put(preview, 32, 84, 330, 300);
        if (mod.Win != null && !mod.Centered)
        {
            Put(Btn("Move it on screen", () => { mod.Toggle.Checked = true; if (mod.On) StartMoving(mod); }), 32, 396, 180, 38);
            Put(Btn("Reset spot", () => { mod.Pos = Home(mod); Save(); Say("Moved " + mod.Name + " back to where it started."); }), 220, 396, 142, 38);
        }

        editY = 84;
        if (mod.Key == "keys")
        {
            Setting("Style", Keycaps.Styles, () => mod.Style, k => mod.Style = k);
            Setting("Show", new[] { "Everything", "No mouse", "Only WASD" }, () => mod.Show, k => mod.Show = k);
        }
        if (mod.Key == "cps") Setting("Show", new[] { "Left and right", "Left", "Right" }, () => mod.Show, k => mod.Show = k);
        if (mod.Key == "cross") Setting("Shape", Prefs.Crosses, () => prefs.Cross, k => prefs.Cross = k);
        if (mod.Key == "clock") Setting("Show", new[] { "Normal", "With seconds" }, () => mod.Show, k => mod.Show = k);
        if (mod.Key == "record")
        {
            Put(Btn("Reset record", () => { prefs.BestCps = 0; Save(); ApplyAccent(); Say("Your CPS record is back to 0."); }), 386, editY, 160, 36);
            editY += 52;
        }
        if (mod.Key == "note")
        {
            Caption("Text", 386, editY, 200);
            var note = new TextBox { Text = prefs.Note, MaxLength = 90, AccessibleName = "Sticky note text" };
            note.TextChanged += (s, e) => { prefs.Note = note.Text; preview.Invalidate(); };
            note.Leave += (s, e) => Save();
            Style(note); Put(note, 398, editY + 29, 318, 20, 7);
            editY += 74;
        }
        if (mod.Key == "playing")
        {
            Caption("Music buttons. In Roblox, press F6, F7 or F8", 386, editY, 342);
            var press = new[] { "SkipPrevious", "TogglePlayPause", "SkipNext" };
            Choices(new[] { "Back (F6)", "Pause (F7)", "Skip (F8)" }, 386, editY + 20, 342, k => Media.Press(press[k]));
            editY += 66;
        }
        if (mod.Key == "shot")
        {
            Setting("Key to press in Roblox", ShotKeyNames, () => mod.Show, k => mod.Show = k);
            Put(Btn("Open folder", OpenShots), 386, editY, 160, 36);
            Put(new Label { Text = "Pictures go in the Cito folder inside your Pictures folder. They show what's on your screen, so your mods are in them too.", Font = Ui.Small, ForeColor = Ui.Dim }, 386, editY + 50, 342, 56);
        }
        if (mod.Key == "time")
        {
            Caption("Last 7 days", 386, editY, 200);
            var games = prefs.Stints.Where(t => t.Day > DateTime.Today.AddDays(-7)).GroupBy(t => t.Id).Where(t => t.Sum(k => k.Seconds) >= 60).OrderByDescending(t => t.Sum(k => k.Seconds)).Take(4).ToList();
            string names = games.Count == 0 ? "Nothing yet. It counts while you're in Roblox." : string.Join("\n", games.Select(t => t.Last().Name));
            Put(new Label { Text = names, UseMnemonic = false, AutoEllipsis = true }, 386, editY + 22, 250, 84);
            Put(new Label { Text = string.Join("\n", games.Select(t => Span(t.Sum(k => k.Seconds)))), TextAlign = ContentAlignment.TopRight }, 638, editY + 22, 90, 84);
            Caption("It only knows the game if you start it with Play in Cito.", 386, editY + 108, 342);
            editY += 138;
        }
        if (mod.Draw != null)
        {
            Caption(mod.Key == "keys" ? "Color when pressed" : "Color", 386, editY, 342);
            var auto = Btn("Auto", () => { mod.Tint = Color.Empty; ApplyAccent(); Save(); });
            Put(auto, 386, editY + 20, 56, 30);
            editMarks.Add(() => Mark(auto, mod.Tint.IsEmpty));
            for (int i = 0; i < Presets.GetLength(0); i++)
            {
                var c = ColorTranslator.FromHtml("#" + Presets[i, 1]);
                var b = Btn("", () => { mod.Tint = c; ApplyAccent(); Save(); });
                b.BackColor = c; b.ForeColor = Ui.On(c); b.AccessibleName = Presets[i, 0];
                Put(b, 450 + i * 31, editY + 20, 28, 30);
                editMarks.Add(() => b.Text = mod.Tint.ToArgb() == c.ToArgb() ? "\u2713" : "");
            }
            var choose = Btn("Choose color", () => PickTint(mod));
            Put(choose, 386, editY + 58, 342, 34);
            // Filled with the color when it's one you made yourself.
            editMarks.Add(() =>
            {
                bool own = !mod.Tint.IsEmpty && !Enumerable.Range(0, Presets.GetLength(0)).Any(i => ColorTranslator.FromHtml("#" + Presets[i, 1]).ToArgb() == mod.Tint.ToArgb());
                choose.BackColor = own ? mod.Tint : Ui.Panel;
                choose.ForeColor = own ? Ui.On(mod.Tint) : Ui.Ink;
            });
            editY += 104;
            Setting("Size", new[] { "Auto" }.Concat(Prefs.Sizes.Select(k => k + "%")).ToArray(), () => Array.IndexOf(Prefs.Sizes, mod.Percent) + 1, k => mod.Percent = k == 0 ? 0 : Prefs.Sizes[k - 1]);
            if (mod.Key != "cross") Setting("Background", Mod.Backs, () => mod.Back, k => mod.Back = k);
            Caption("Auto uses the color and size from the Look page.", 386, editY, 342);
        }
        foreach (var mark in editMarks) mark();
        ShowPage(editPage);
        Say(mod.Info + ".");
    }

    // The color picker for one mod. It takes the place of the settings, so the preview stays in view.
    void PickTint(Mod mod)
    {
        var settings = editPage.Controls.Cast<Control>().Where(c => c.Left >= P(386) && c.Top >= P(84)).ToList();
        var picker = new Page { BackColor = Ui.Bg, S = S, Accent = () => HiOf(mod) };
        page = editPage;
        Put(picker, 380, 84, 354, 440);
        page = picker;
        Caption("Color for " + mod.Name, 6, 0, 342);
        var area = new ColorField { S = S, AccessibleName = "Color strength and brightness" }; Put(area, 6, 22, 342, 226);
        var bar = new ColorField { S = S, Bar = true, AccessibleName = "Hue" }; Put(bar, 6, 260, 342, 30);
        Caption("Color code", 6, 304, 200);
        var code = new TextBox { MaxLength = 7, AccessibleName = "Color code" };
        Style(code); Put(code, 18, 333, 160, 20, 7);
        bool filling = false;
        Action<Color> show = c => { filling = true; code.Text = "#" + c.R.ToString("X2") + c.G.ToString("X2") + c.B.ToString("X2"); filling = false; };
        Action<Color> use = c => { mod.Tint = c; ApplyAccent(); };
        area.Picked = () => { var c = ColorField.FromHsv(area.Hue, area.Sat, area.Val); show(c); use(c); };
        bar.Picked = () => { area.Hue = bar.Hue; area.Invalidate(); area.Picked(); };
        code.TextChanged += (s, e) =>
        {
            if (filling || !Regex.IsMatch(code.Text, "^#?[0-9A-Fa-f]{6}$")) return;
            area.Set(ColorTranslator.FromHtml("#" + code.Text.TrimStart('#')));
            bar.Hue = area.Hue; bar.Invalidate();
            use(ColorField.FromHsv(area.Hue, area.Sat, area.Val));
        };
        area.Set(HiOf(mod)); bar.Hue = area.Hue;
        show(HiOf(mod));
        Action close = () =>
        {
            foreach (var c in settings) c.Visible = true;
            picker.Dispose();
            Save();
        };
        code.KeyDown += (s, e) => { if (e.KeyCode == Keys.Enter) { e.SuppressKeyPress = true; BeginInvoke(close); } };
        var done = Btn("Done", () => BeginInvoke(close)); done.Font = Ui.Bold;
        Put(done, 208, 326, 140, 34);
        foreach (var c in settings) c.Visible = false;
        area.Focus();
    }

    // The real mod on a bit of sky, live.
    void DrawEditPreview(Graphics g, Mod mod, Size size)
    {
        var all = new RectangleF(0, 0, size.Width, size.Height);
        if (mod.Key == "time") { DrawWeek(g, all); return; }
        var sky = Color.FromArgb(120, 170, 215);
        Ui.Box(g, all, 14 * S, sky, sky, S);
        g.TextRenderingHint = TextRenderingHint.AntiAlias;
        if (mod.Key == "shot")
        {
            if (lastShot == null) { TextRenderer.DrawText(g, "Press " + ShotKeyNames[mod.Show] + " in Roblox.\nYour last picture shows here.", Ui.Body, Rectangle.Round(all), Color.White, sky, TextFormatFlags.HorizontalCenter | TextFormatFlags.VerticalCenter); return; }
            float k = Math.Min((all.Width - 24 * S) / lastShot.Width, (all.Height - 24 * S) / lastShot.Height), w = lastShot.Width * k, h = lastShot.Height * k;
            g.DrawImage(lastShot, (all.Width - w) / 2, (all.Height - h) / 2, w, h);
            return;
        }
        float scale = Math.Min(ScaleOf(mod), Math.Min((all.Width - 20 * S) / mod.Size.Width, (all.Height - 20 * S) / mod.Size.Height));
        g.TranslateTransform((all.Width - mod.Size.Width * scale) / 2, (all.Height - mod.Size.Height * scale) / 2);
        g.ScaleTransform(scale, scale);
        drawingPreview = true;
        mod.Draw(g);
        drawingPreview = false;
    }

    // Hours for each of the last 7 days.
    void DrawWeek(Graphics g, RectangleF r)
    {
        Ui.Box(g, r, 14 * S, Ui.Panel, Ui.Line, S);
        var days = Enumerable.Range(0, 7).Select(i => DateTime.Today.AddDays(i - 6)).ToList();
        double most = Math.Max(3600, days.Max(d => prefs.PlayedOn(d)));
        float step = (r.Width - 28 * S) / 7, bottom = r.Bottom - 34 * S, tall = bottom - r.Top - 40 * S;
        for (int i = 0; i < 7; i++)
        {
            double played = prefs.PlayedOn(days[i]);
            float h = Math.Max(4 * S, (float)(played / most) * tall), x = r.X + 14 * S + i * step;
            using (var path = Ui.Round(new RectangleF(x + 6 * S, bottom - h, step - 12 * S, h), Math.Min(6 * S, h / 2))) using (var b = new SolidBrush(played == 0 ? Ui.Line : i == 6 ? accent : Color.FromArgb(150, accent))) g.FillPath(b, path);
            var center = TextFormatFlags.HorizontalCenter | TextFormatFlags.NoPrefix | TextFormatFlags.NoPadding;
            TextRenderer.DrawText(g, i == 6 ? "Today" : days[i].ToString("ddd"), Ui.Small, new Rectangle((int)x, (int)(bottom + 8 * S), (int)step, (int)(18 * S)), i == 6 ? Ui.Ink : Ui.Dim, Ui.Panel, center);
            if (played >= 60) TextRenderer.DrawText(g, played >= 3600 ? (played / 3600).ToString("0.0") + "h" : (int)(played / 60) + "m", Ui.Small, new Rectangle((int)x, (int)(bottom - h - 20 * S), (int)step, (int)(18 * S)), Ui.Dim, Ui.Panel, center);
        }
    }

    PickTile Tile(string name, int x, int y, int w, int h, Action click, Action<Graphics, RectangleF> picture)
    {
        var t = new PickTile { Text = name, S = S, Accent = () => accent, Picture = picture };
        t.Click += (s, e) => click();
        Put(t, x, y, w, h);
        return t;
    }

    void BuildShaders()
    {
        page = shadersPage;
        Put(new Label { Text = "Shaders", Font = Ui.Title }, 28, 22, 400, 36);
        AddToggle(Find("shader"), 32, 72, 696, 54, false);
        lookTiles = Shaders.Looks.Select((l, i) => Tile(l.Name, 32 + i % 3 * 236, 140 + i / 3 * 152, 224, 142,
            () => { prefs.Shader = i; ApplyAccent(); Save(); },
            (g, r) => { using (var path = Ui.Round(r, 9 * S)) using (var b = new TextureBrush(lookPictures[i])) { b.TranslateTransform(r.X, r.Y); b.ScaleTransform(r.Width / lookPictures[i].Width, r.Height / lookPictures[i].Height); g.FillPath(b, path); } })).ToArray();
        Caption("Strength", 32, 452, 200);
        strengths = Choices(Shaders.Strengths, 32, 474, 342, k => { prefs.Strength = k; DrawLooks(); ApplyAccent(); Save(); });
        Caption("Real shadows and reflections would mean changing Roblox itself, which can get you banned.", 32, 530, 696);
        DrawLooks();
    }

    void DrawLooks() { for (int i = 0; i < lookPictures.Length; i++) lookPictures[i] = Shaders.Preview(P(214), P(112), i, prefs.Strength); }

    void BuildCursor()
    {
        page = cursorPage;
        Put(new Label { Text = "Cursor", Font = Ui.Title }, 28, 22, 400, 36);
        Caption("Normal cursor", 32, 70, 300);
        pointerTiles = PointerTiles(0, 92);
        Caption("Shift lock and first person", 32, 194, 300);
        lockTiles = PointerTiles(1, 216);
        Caption("Size", 32, 318, 200);
        pointerSizes = Choices(new[] { "Small", "Medium", "Large", "Huge" }, 32, 340, 342, k => { prefs.PointerSize = Pointers.Sizes[k]; ApplyAccent(); Save(); });
        Caption("Your uploaded cursor points with its", 386, 318, 342);
        corners = Choices(new[] { "Top left corner", "Middle" }, 386, 340, 342, k => { prefs.UploadAtCorner = k == 0; ApplyAccent(); Save(); });
        Put(new Label { Text = "Pick Roblox to go back to the normal Roblox cursor or shift lock.\nWhile you play, Cito hides the Windows cursor and shows yours. Leave the game and the normal one comes back. It never changes Roblox's files.",
            Font = Ui.Small, ForeColor = Ui.Dim }, 32, 396, 696, 60);
    }

    PickTile[] PointerTiles(int slot, int y)
    {
        // Roblox's own first, then the library, then the upload.
        return Enumerable.Range(-1, Pointers.Upload + 2).Select(which => Tile(which < 0 ? "Roblox" : which == Pointers.Upload ? "Upload" : Pointers.Names[which], 32 + (which + 1) * 78, y, 72, 88,
            () => PickPointer(slot, which), (g, r) =>
            {
                if (which < 0) { TextRenderer.DrawText(g, "Off", Ui.Bold, Rectangle.Round(r), Ui.Dim, TextFormatFlags.HorizontalCenter | TextFormatFlags.VerticalCenter); return; }
                var old = g.Save();
                float side = Math.Min(r.Width, r.Height) - 14 * S;
                g.TranslateTransform(r.X + (r.Width - side) / 2, r.Y + (r.Height - side) / 2);
                g.ScaleTransform(side / 64, side / 64);
                if (which < Pointers.Upload) Pointers.Draw(g, which, accent);
                else if (uploads[slot] != null) Pointers.DrawUpload(g, uploads[slot], false);
                else using (var pen = new Pen(Ui.Dim, 5) { StartCap = LineCap.Round, EndCap = LineCap.Round }) { g.DrawLine(pen, 32, 14, 32, 50); g.DrawLine(pen, 14, 32, 50, 32); }
                g.Restore(old);
            })).ToArray();
    }

    void PickPointer(int slot, int which)
    {
        bool again = (slot == 0 ? prefs.Pointer : prefs.LockPointer) == which;
        // Upload asks for a picture the first time, and again when it is already chosen.
        if (which == Pointers.Upload && (uploads[slot] == null || again) && !AskForUpload(slot)) return;
        if (slot == 0) prefs.Pointer = which; else prefs.LockPointer = which;
        ApplyAccent();
        Save();
        if (which == Pointers.Upload) Say("Using your picture. Click Upload again to change it.");
    }

    bool AskForUpload(int slot)
    {
        using (var d = new OpenFileDialog { Title = "Pick a cursor picture", Filter = "Pictures|*.png;*.jpg;*.jpeg;*.gif;*.bmp" })
            return d.ShowDialog(this) == DialogResult.OK && UsePicture(slot, d.FileName);
    }

    bool UsePicture(int slot, string file)
    {
        try
        {
            var png = Pointers.Import(file);
            SavePicture(UploadFile(slot), png);
            uploads[slot] = new Bitmap(new MemoryStream(png));
            uploadCount++;
            return true;
        }
        catch (Exception ex) { Program.Log("Upload: " + ex.Message); Say("That picture couldn't be opened. Try a PNG or JPG."); return false; }
    }

    void DrawPointer(Graphics g)
    {
        g.ScaleTransform(pointer.Size.Width / 64f, pointer.Size.Width / 64f);
        int slot = locked ? 1 : 0;
        if (shownPointer < Pointers.Upload) Pointers.Draw(g, shownPointer, accent);
        else if (uploads[slot] != null) Pointers.DrawUpload(g, uploads[slot], slot == 0 && prefs.UploadAtCorner);
    }

    // With pad, the page paints a rounded box that much bigger behind the control.
    void Put(Control c, int x, int y, int w, int h, int pad = 0)
    {
        c.SetBounds(P(x), P(y), P(w), P(h));
        page.Controls.Add(c);
        if (pad == 0) return; // no box
        var on = page;
        on.Boxes[c] = P(pad);
        c.GotFocus += (s, e) => on.Invalidate();
        c.LostFocus += (s, e) => on.Invalidate();
    }

    void BuildAccountPage()
    {
        page = account;
        logo = new Logo { Accent = () => accent }; Put(logo, 448, 52, 64, 64);
        Put(new Label { Text = "Add your Roblox account", Font = Ui.Title, TextAlign = ContentAlignment.MiddleCenter }, 230, 130, 500, 40);
        Put(new Label { Text = "Type your username to show your name and avatar in Cito Client.", ForeColor = Ui.Dim, TextAlign = ContentAlignment.MiddleCenter }, 230, 174, 500, 24);
        Put(new Label { Text = "Roblox username", Font = Ui.Small, ForeColor = Ui.Dim }, 300, 222, 360, 18);
        username = new TextBox { MaxLength = 20, AccessibleName = "Roblox username" };
        username.KeyDown += (s, e) => { if (e.KeyCode == Keys.Enter) { e.SuppressKeyPress = true; AddAccount(); } };
        Style(username); Put(username, 316, 254, 328, 20, 10);
        addAccount = Btn("Add account", AddAccount); addAccount.Font = Ui.Bold; Put(addAccount, 300, 300, 360, 44);
        skipAccount = Btn("", () => { if (prefs.UserName == "") prefs.SkippedAccount = true; Save(); ShowAccount(false); }); Put(skipAccount, 300, 354, 360, 40);
        removeAccount = Btn("Remove account", RemoveAccount); Put(removeAccount, 300, 404, 360, 40);
        accountNote = new Label { ForeColor = Ui.Ink, TextAlign = ContentAlignment.TopCenter }; Put(accountNote, 230, 458, 500, 44);
        Put(new Label { Text = "Only your username is needed. Never type your Roblox password here.\nPlay uses whichever account is signed in inside the Roblox app. Cito Client is not made by Roblox.",
            Font = Ui.Small, ForeColor = Ui.Dim, TextAlign = ContentAlignment.TopCenter }, 180, 516, 600, 44);
    }

    void ShowAccount(bool on)
    {
        bool has = prefs.UserName != "";
        ShowPage(on ? account : home);
        skipAccount.Text = has ? "Back" : "Skip for now";
        removeAccount.Visible = has;
        accountNote.Text = "";
        username.Text = prefs.UserName;
        if (on) username.Select();
    }

    // Friends, chat and parties stay in Roblox: its rules forbid other apps from copying those features.
    void OpenFriends()
    {
        if (!OpenSite("https://www.roblox.com/users/friends")) return;
        Say("Add friends on the page that opened. To make a party and chat, open the Roblox app, go to Party and press +.");
    }

    void ShowPage(Page p)
    {
        if (editPage.Visible && p != editPage) Save();
        if (look.Visible && p != look) Save(); // the color, size and crosshair apply as you change them
        foreach (var k in new[] { home, searchPage, modsPage, editPage, shadersPage, cursorPage, look, friendsPage, account }) k.Visible = k == p;
        side.Visible = foot.Visible = p != account;
        navHome.Selected = p == home; navSearch.Selected = p == searchPage; navMods.Selected = p == modsPage || p == editPage; navShaders.Selected = p == shadersPage; navCursor.Selected = p == cursorPage; navLook.Selected = p == look; navFriends.Selected = p == friendsPage;
        side.Invalidate(true);
        if (p == home) { FillRecent(); list.Select(); }
        if (p == searchPage) { ShowFound(); searchBox.Select(); }
        if (status != null) Say(HomeText);
    }

    // Asked for once per game each time Cito runs, then kept on this computer.
    void GetThumbnail(Recent f)
    {
        if (!thumbnailsAsked.Add(f.Id)) return;
        ThreadPool.QueueUserWorkItem(_ =>
        {
            byte[] png = null;
            try { png = Recent.Thumbnail(f.Id); } catch (Exception ex) { Program.Log("Thumbnail " + f.Id + ": " + ex.Message); }
            if (png != null) finished.Enqueue(() => { SavePicture(f.PictureFile, png); FillRecent(); });
        });
    }

    void FillRecent()
    {
        foreach (var c in cards) c.Dispose();
        cards.Clear();
        page = home;
        for (int i = 0; i < Math.Min(4, prefs.Recents.Count); i++)
        {
            var f = prefs.Recents[i];
            var card = new GameCard { Text = f.Name, When = f.WhenText(), Accent = () => accent, S = S, Picture = LoadPicture(f.PictureFile), AccessibleName = "Play " + f.Name };
            if (card.Picture == null) GetThumbnail(f);
            card.Click += (s, e) => Play(new Game { Id = f.Id, Name = f.Name });
            Put(card, 32 + i % 2 * 354, 94 + i / 2 * 74, 342, 66);
            cards.Add(card);
        }
        recentNote.Visible = cards.Count == 0;
    }

    void ShowUser()
    {
        bool has = prefs.UserName != "";
        avatar.Picture = has ? LoadPicture(Account.PictureFile) : null;
        avatar.Text = has ? prefs.UserName : "+";
        avatar.Invalidate();
        navAccount.Text = has ? prefs.UserName : "Add account";
    }

    void AddAccount()
    {
        string typed = username.Text.Trim().TrimStart('@');
        if (!Prefs.ValidName(typed)) { accountNote.Text = "Usernames are 3 to 20 letters, numbers or underscores. Use your username, not your display name."; return; }
        if (!addAccount.Enabled) return;
        addAccount.Enabled = false;
        accountNote.Text = "Looking for " + typed + " on Roblox...";
        ThreadPool.QueueUserWorkItem(_ =>
        {
            string name = "", problem = null;
            byte[] picture = null;
            try
            {
                var found = Account.Find(typed);
                if (found != null) { name = found.Name; picture = Account.Picture(found.Id); }
                else problem = "Roblox has no user called " + typed + ". Check the spelling.";
            }
            catch (Exception ex)
            {
                Program.Log("Account lookup: " + ex.Message);
                if (name == "") problem = "Couldn't reach Roblox. Check your internet and try again."; // a missing picture alone is fine
            }
            finished.Enqueue(() => AccountFound(name, picture, problem));
        });
    }

    void AccountFound(string name, byte[] picture, string problem)
    {
        addAccount.Enabled = true;
        if (problem != null) { accountNote.Text = problem; return; }
        prefs.UserName = name; prefs.SkippedAccount = false;
        SavePicture(Account.PictureFile, picture);
        Save(); ShowUser();
        if (account.Visible) ShowPage(home);
        Say(picture == null ? "Added " + name + ", but couldn't get the avatar. Add the account again to retry." : "Added " + name + ".");
    }

    static void SavePicture(string file, byte[] picture)
    {
        try
        {
            Directory.CreateDirectory(Path.GetDirectoryName(file));
            if (picture == null) File.Delete(file); else File.WriteAllBytes(file, picture);
        }
        catch (IOException ex) { Program.Log("Avatar: " + ex.Message); } catch (UnauthorizedAccessException ex) { Program.Log("Avatar: " + ex.Message); }
    }

    // Work done off the UI thread leaves its last step here, and Tick runs it.
    readonly System.Collections.Concurrent.ConcurrentQueue<Action> finished = new System.Collections.Concurrent.ConcurrentQueue<Action>();

    void RemoveAccount()
    {
        prefs.UserName = ""; prefs.SkippedAccount = true;
        SavePicture(Account.PictureFile, null);
        Save(); ShowUser(); ShowAccount(false);
        Say("Removed your account from Cito Client.");
    }

    Button Btn(string text, Action click)
    {
        var b = new RoundButton { Text = text, BackColor = Ui.Panel, ForeColor = Ui.Ink, S = S };
        b.Click += (s, e) => click();
        return b;
    }
    static void Style(TextBox t) { t.BackColor = Ui.Panel; t.ForeColor = Ui.Ink; t.BorderStyle = BorderStyle.None; }
    TextBox Box(string label)
    {
        var t = new TextBox { AccessibleName = label };
        Style(t);
        t.KeyDown += (s, e) => { if (e.KeyCode == Keys.Enter) { e.SuppressKeyPress = true; AddGame(); } };
        return t;
    }

    void Say(string text) { status.Text = text; }

    void ApplyAccent()
    {
        play.BackColor = accent; play.ForeColor = Ui.On(accent);
        addAccount.BackColor = accent; addAccount.ForeColor = Ui.On(accent);
        for (int i = 0; i < sizes.Length; i++) Mark(sizes[i], Prefs.Sizes[i] == prefs.Size);
        for (int i = 0; i < strengths.Length; i++) Mark(strengths[i], i == prefs.Strength);
        for (int i = 0; i < pointerSizes.Length; i++) Mark(pointerSizes[i], Pointers.Sizes[i] == prefs.PointerSize);
        for (int i = 0; i < corners.Length; i++) Mark(corners[i], i == 0 == prefs.UploadAtCorner);
        for (int i = 0; i < lookTiles.Length; i++) lookTiles[i].Chosen = i == prefs.Shader;
        for (int i = 0; i < pointerTiles.Length; i++) { pointerTiles[i].Chosen = i - 1 == prefs.Pointer; lockTiles[i].Chosen = i - 1 == prefs.LockPointer; }
        foreach (var mark in editMarks) mark();
        MarkProfiles();
        if (editPreview != null) editPreview.Invalidate();
        preview.Invalidate();
        foreach (var m in mods.Where(k => k.Win != null)) m.Win.Redraw(ScaleOf(m));
        Invalidate(true);
    }

    void Mark(Button b, bool on) { b.BackColor = on ? accent : Ui.Panel; b.ForeColor = on ? Ui.On(accent) : Ui.Ink; }

    void FillList(int select)
    {
        list.Items.Clear();
        foreach (var g in games) list.Items.Add(g.Name);
        if (games.Count > 0) list.SelectedIndex = Math.Max(0, Math.Min(select, games.Count - 1));
    }

    void DrawGame(object s, DrawItemEventArgs e)
    {
        if (e.Index < 0) return;
        bool sel = (e.State & DrawItemState.Selected) != 0;
        using (var b = new SolidBrush(Ui.Panel)) e.Graphics.FillRectangle(b, e.Bounds);
        if (sel) Ui.Box(e.Graphics, e.Bounds, 9 * S, Ui.Line, Ui.Line, S);
        var r = new Rectangle(e.Bounds.X + P(14), e.Bounds.Y, e.Bounds.Width - P(20), e.Bounds.Height);
        TextRenderer.DrawText(e.Graphics, games[e.Index].Name, Ui.Body, r, Ui.Ink, sel ? Ui.Line : Ui.Panel, TextFormatFlags.VerticalCenter | TextFormatFlags.EndEllipsis | TextFormatFlags.NoPrefix);
    }

    void Play()
    {
        if (list.SelectedIndex < 0) { Say("Add a game first, then press Play."); return; }
        Play(games[list.SelectedIndex]);
    }

    void Play(Game g)
    {
        try
        {
            // As administrator, go through Explorer so Roblox itself still opens as a normal app.
            string url = "roblox://placeId=" + g.Id;
            Process.Start(IsAdmin() ? new ProcessStartInfo("explorer.exe", "\"" + url + "\"") : new ProcessStartInfo(url) { UseShellExecute = true });
            prefs.Played(g, DateTime.Now);
            Save();
            BeginInvoke((Action)FillRecent); // later, because this can run inside a click on one of the cards
            Say("Opening " + g.Name + " in Roblox...");
        }
        catch (System.ComponentModel.Win32Exception)
        {
            Say("Couldn't open the Roblox app. Check that Roblox is installed, then try again.");
        }
    }

    void AddGame()
    {
        var g = Store.ParseGame(link.Text, title.Text);
        if (g == null) { Say("That doesn't have a place ID in it. Open the game on roblox.com and copy the link from the address bar."); link.Focus(); return; }
        KeepGame(g);
        link.Text = title.Text = "";
    }

    void KeepGame(Game g)
    {
        int at = games.FindIndex(k => k.Id == g.Id);
        if (at >= 0) { games[at] = g; Say("Updated " + g.Name + "."); }
        else { at = games.Count; games.Add(g); Say("Added " + g.Name + "."); }
        FillList(at);
        Save();
    }

    void RemoveGame()
    {
        int i = list.SelectedIndex;
        if (i < 0) return;
        Say("Removed " + games[i].Name + ".");
        games.RemoveAt(i);
        FillList(i);
        Save();
    }

    // ---- Edit mode ----
    IEnumerable<Mod> Movable { get { return mods.Where(m => m.On && m.Win != null && !m.Centered); } }
    bool RobloxOpen { get { return Native.IsWindow(robloxWindow) && !Native.IsIconic(robloxWindow); } }

    void StartMoving() { StartMoving(null); }
    void StartMoving(Mod first)
    {
        if (moving) return;
        if (!Movable.Any()) { Say("Turn on a mod first, then you can move it."); return; }
        area = Screen.PrimaryScreen.WorkingArea;
        Native.RECT r;
        var o = new Native.POINT();
        if (RobloxOpen && Native.GetClientRect(robloxWindow, out r) && Native.ClientToScreen(robloxWindow, ref o)) area = new Rectangle(o.X, o.Y, r.R, r.B);

        dim = new EditForm { BackColor = Color.Black, Opacity = 0.55, Bounds = area, Key = EditKey };
        dim.Paint += (s, e) =>
        {
            using (var pen = new Pen(accent, Math.Max(2, P(2))))
            {
                if (guideX != int.MinValue) e.Graphics.DrawLine(pen, guideX - area.X, 0, guideX - area.X, area.Height);
                if (guideY != int.MinValue) e.Graphics.DrawLine(pen, 0, guideY - area.Y, area.Width, guideY - area.Y);
            }
        };
        bar = new EditForm { BackColor = Ui.Side, Font = Ui.Body, Size = new Size(P(640), P(60)), Key = EditKey };
        bar.Location = new Point(area.X + (area.Width - bar.Width) / 2, area.Bottom - bar.Height - P(24));
        page = new Page { BackColor = Ui.Side, Dock = DockStyle.Fill, S = S, Accent = () => accent };
        bar.Controls.Add(page);
        Put(new Label { Text = "Drag a mod and it snaps into line. Arrow keys nudge it.\nHold Alt to turn off snapping.", Font = Ui.Small, ForeColor = Ui.Dim, TextAlign = ContentAlignment.MiddleLeft }, 18, 10, 370, 40);
        Put(Btn("Tidy up", TidyUp), 402, 11, 108, 38);
        var done = Btn("Done", StopMoving); done.Font = Ui.Bold; done.BackColor = accent; done.ForeColor = Ui.On(accent); Put(done, 518, 11, 104, 38);

        moving = true;
        lastInEdit = DateTime.Now;
        Select(first ?? Movable.First());
        dim.Show();
        dim.Activate();
        WindowState = FormWindowState.Minimized; // after dim has the focus, so Windows doesn't hand it to another app
        Tick();
        foreach (var m in mods.Where(k => k.Win != null && k.Win.Visible)) Native.SetWindowPos(m.Win.Handle, new IntPtr(-1), 0, 0, 0, 0, 0x13);
        bar.Show();
        int round = 2;
        Native.DwmSetWindowAttribute(bar.Handle, 33, ref round, 4);
        dim.Pinned = true;
        dim.Activate();
    }

    void StopMoving() { StopMoving(true); }
    void StopMoving(bool backToMenu)
    {
        if (!moving) return;
        moving = false;
        foreach (var m in mods) m.Selected = false;
        guideX = guideY = int.MinValue;
        Save();
        if (backToMenu)
        {
            WindowState = FormWindowState.Normal;
            Activate();
            TopMost = RobloxOpen;
            Say("Saved where your mods go.");
        }
        dim.Close(); bar.Close();
        dim = bar = null;
    }

    void Select(Mod mod) { foreach (var m in mods) m.Selected = m == mod; }

    Point DragMod(Mod mod, Point to)
    {
        if (!moving) return mod.Pos;
        Select(mod);
        var size = mod.Win.PixelSize;
        bool free = (ModifierKeys & Keys.Alt) != 0;
        int reach = free ? -1 : P(9), gap = (int)Math.Round(8 * ModScale), margin = P(24);
        var others = Movable.Where(m => m != mod).Select(m => new Rectangle(m.Pos, m.Win.PixelSize)).ToList();
        var at = new Point(Snap.Find(to.X, size.Width, others.Select(o => new[] { o.Left, o.Right }).ToList(), area.Left, area.Right, margin, gap, reach, out guideX),
            Snap.Find(to.Y, size.Height, others.Select(o => new[] { o.Top, o.Bottom }).ToList(), area.Top, area.Bottom, margin, gap, reach, out guideY));
        dim.Invalidate();
        return at;
    }

    bool EditKey(Keys k)
    {
        var key = k & Keys.KeyCode;
        if (key == Keys.Escape || key == Keys.Enter) { StopMoving(); return true; }
        int step = (k & Keys.Shift) != 0 ? P(10) : 1;
        int x = key == Keys.Left ? -step : key == Keys.Right ? step : 0, y = key == Keys.Up ? -step : key == Keys.Down ? step : 0;
        var mod = mods.Find(m => m.Selected);
        if (x == 0 && y == 0 || mod == null) return false;
        var size = mod.Win.PixelSize;
        mod.Pos = new Point(Math.Max(area.Left, Math.Min(mod.Pos.X + x, area.Right - size.Width)), Math.Max(area.Top, Math.Min(mod.Pos.Y + y, area.Bottom - size.Height)));
        guideX = guideY = int.MinValue;
        dim.Invalidate();
        return true;
    }

    // Stacks the mods that are on in neat columns from the top left, with no holes for the ones that are off.
    void TidyUp()
    {
        int gap = (int)Math.Round(8 * ModScale), top = area.Top + P(86), x = area.Left + P(24), y = top, wide = 0;
        foreach (var m in Movable)
        {
            var size = m.Win.PixelSize;
            if (y > top && y + size.Height > area.Bottom - P(24)) { x += wide + gap; y = top; wide = 0; }
            m.Pos = new Point(x, y);
            y += size.Height + gap;
            wide = Math.Max(wide, size.Width);
        }
        guideX = guideY = int.MinValue;
        dim.Invalidate();
    }

    static readonly string[,] Presets = { { "Mango", "FFB627" }, { "Coral", "FF7A5C" }, { "Pink", "FF78AA" }, { "Purple", "B58AFF" },
        { "Blue", "5AA9FF" }, { "Sky", "5AC8FA" }, { "Mint", "4FE0B0" }, { "Lime", "A6E34B" }, { "White", "F0F1F5" } };

    void BuildFriends()
    {
        page = friendsPage;
        Put(new Label { Text = "Friends", Font = Ui.Title }, 28, 22, 200, 36);
        Put(Btn("Open Roblox friends", OpenFriends), 548, 22, 180, 38);
        Caption("Add a friend by username", 32, 70, 400);
        friendName = new TextBox { MaxLength = 21, AccessibleName = "Friend's username" };
        friendName.KeyDown += (s, e) => { if (e.KeyCode == Keys.Enter) { e.SuppressKeyPress = true; AddFriend(); } };
        Style(friendName); Put(friendName, 44, 99, 552, 20, 7);
        friendAdd = Btn("Add", AddFriend); Put(friendAdd, 616, 92, 112, 34);

        friendList = new ListBox { BackColor = Ui.Panel, ForeColor = Ui.Ink, BorderStyle = BorderStyle.None, DrawMode = DrawMode.OwnerDrawFixed, ItemHeight = P(52), IntegralHeight = false, AccessibleName = "Friends" };
        friendList.DrawItem += DrawFriend;
        friendList.DoubleClick += (s, e) => OpenProfile();
        friendList.KeyDown += (s, e) => { if (e.KeyCode == Keys.Enter) OpenProfile(); else if (e.KeyCode == Keys.Delete) RemoveFriend(); };
        Put(friendList, 38, 146, 684, 364, 6);
        friendNote = new Label { Text = "No friends here yet. Type a username above and press Add.", BackColor = Ui.Panel, ForeColor = Ui.Dim, TextAlign = ContentAlignment.MiddleCenter }; Put(friendNote, 60, 270, 640, 60);
        friendNote.BringToFront();
        var open = Btn("Open profile", OpenProfile); open.Font = Ui.Bold; Put(open, 32, 526, 160, 38);
        Put(Btn("Remove", RemoveFriend), 202, 526, 110, 38);
        Caption("Roblox won't share your full friends list without a login.", 326, 537, 402);
        foreach (var f in prefs.Friends) f.Picture = LoadPicture(f.PictureFile);
        FillFriends(0);
    }

    // Null if it isn't there or can't be read; the first letter of the name shows instead.
    static Image LoadPicture(string file)
    {
        try
        {
            if (File.Exists(file)) using (var img = Image.FromStream(new MemoryStream(File.ReadAllBytes(file)))) return new Bitmap(img);
        }
        catch (Exception ex) { Program.Log("Picture: " + ex.Message); }
        return null;
    }

    void AddFriend()
    {
        string typed = friendName.Text.Trim().TrimStart('@');
        if (!friendAdd.Enabled) return;
        if (!Prefs.ValidName(typed)) { Say("Usernames are 3 to 20 letters, numbers or underscores. Use the username, not the display name."); return; }
        friendAdd.Enabled = false;
        Say("Looking for " + typed + " on Roblox...");
        ThreadPool.QueueUserWorkItem(_ =>
        {
            Friend found = null;
            byte[] picture = null;
            string problem = null;
            try
            {
                found = Account.Find(typed);
                if (found != null) picture = Account.Picture(found.Id);
                else problem = "Roblox has no user called " + typed + ". Check the spelling.";
            }
            catch (Exception ex)
            {
                Program.Log("Friend lookup: " + ex.Message);
                if (found == null) problem = "Couldn't reach Roblox. Check your internet and try again."; // a missing picture alone is fine
            }
            finished.Enqueue(() => FriendFound(found, picture, problem));
        });
    }

    void FriendFound(Friend f, byte[] picture, string problem)
    {
        friendAdd.Enabled = true;
        if (problem != null) { Say(problem); return; }
        SavePicture(f.PictureFile, picture);
        f.Picture = LoadPicture(f.PictureFile);
        prefs.Friends.RemoveAll(k => k.Id == f.Id); // adding someone again refreshes them
        prefs.Friends.Add(f);
        prefs.Friends.Sort((a, b) => string.Compare(a.Display, b.Display, StringComparison.CurrentCultureIgnoreCase));
        FillFriends(prefs.Friends.IndexOf(f));
        friendName.Text = "";
        Save();
        Say("Added " + f.Display + ".");
    }

    void RemoveFriend()
    {
        int i = friendList.SelectedIndex;
        if (i < 0) return;
        var f = prefs.Friends[i];
        prefs.Friends.RemoveAt(i);
        SavePicture(f.PictureFile, null);
        FillFriends(i);
        Save();
        Say("Removed " + f.Display + " from Cito Client. You're still friends on Roblox.");
    }

    void FillFriends(int select)
    {
        friendList.BeginUpdate();
        friendList.Items.Clear();
        foreach (var f in prefs.Friends) friendList.Items.Add(f.Display + " @" + f.Name);
        if (prefs.Friends.Count > 0) friendList.SelectedIndex = Math.Max(0, Math.Min(select, prefs.Friends.Count - 1));
        friendList.EndUpdate();
        friendNote.Visible = prefs.Friends.Count == 0;
    }

    void DrawFriend(object s, DrawItemEventArgs e)
    {
        if (e.Index < 0 || e.Index >= prefs.Friends.Count) return;
        var f = prefs.Friends[e.Index];
        var g = e.Graphics;
        bool sel = (e.State & DrawItemState.Selected) != 0;
        var back = sel ? Ui.Line : Ui.Panel;
        using (var b = new SolidBrush(Ui.Panel)) g.FillRectangle(b, e.Bounds);
        if (sel) Ui.Box(g, e.Bounds, 9 * S, Ui.Line, Ui.Line, S);
        g.SmoothingMode = SmoothingMode.AntiAlias;
        Avatar.Draw(g, new RectangleF(e.Bounds.X + 12 * S, e.Bounds.Y + 8 * S, 36 * S, 36 * S), f.Picture, f.Display, accent);
        int x = e.Bounds.X + P(60), w = e.Bounds.Width - P(72);
        TextRenderer.DrawText(g, f.Display, Ui.Bold, new Rectangle(x, e.Bounds.Y + P(7), w, P(20)), Ui.Ink, back, TextFormatFlags.EndEllipsis | TextFormatFlags.NoPrefix);
        TextRenderer.DrawText(g, "@" + f.Name, Ui.Small, new Rectangle(x, e.Bounds.Y + P(27), w, P(18)), Ui.Dim, back, TextFormatFlags.EndEllipsis | TextFormatFlags.NoPrefix);
    }

    void OpenProfile()
    {
        if (friendList.SelectedIndex < 0) return;
        OpenSite("https://www.roblox.com/users/" + prefs.Friends[friendList.SelectedIndex].Id + "/profile");
    }

    bool OpenSite(string url)
    {
        try { Process.Start(new ProcessStartInfo(url) { UseShellExecute = true }); return true; }
        catch (System.ComponentModel.Win32Exception) { Say("Couldn't open your browser. Go to roblox.com instead."); return false; }
    }

    void BuildLook()
    {
        page = look;
        Put(new Label { Text = "Look", Font = Ui.Title }, 28, 22, 400, 36);
        Caption("Color", 32, 70, 200);
        square = new ColorField { S = S, AccessibleName = "Color strength and brightness" }; Put(square, 32, 92, 390, 230);
        hue = new ColorField { S = S, Bar = true, AccessibleName = "Hue" }; Put(hue, 32, 336, 390, 30);
        square.Picked = () => UseColor(ColorField.FromHsv(square.Hue, square.Sat, square.Val), false);
        hue.Picked = () => { square.Hue = hue.Hue; square.Invalidate(); square.Picked(); };
        for (int i = 0; i < Presets.GetLength(0); i++)
        {
            var c = ColorTranslator.FromHtml("#" + Presets[i, 1]);
            var b = Btn("", () => UseColor(c, true));
            b.BackColor = c; b.AccessibleName = Presets[i, 0];
            Put(b, 32 + i * 44, 382, 36, 36);
        }
        Caption("Color code", 32, 434, 200);
        hex = new TextBox { MaxLength = 7, AccessibleName = "Color code" };
        hex.TextChanged += (s, e) =>
        {
            if (!settingHex && Regex.IsMatch(hex.Text, "^#?[0-9A-Fa-f]{6}$")) UseColor(ColorTranslator.FromHtml("#" + hex.Text.TrimStart('#')), true);
        };
        Style(hex); Put(hex, 44, 463, 366, 20, 7);

        Caption("Preview", 446, 70, 200);
        preview = new Page { BackColor = Ui.Bg, S = S };
        preview.Paint += DrawPreview;
        Put(preview, 446, 92, 282, 274);
        Caption("Mod size", 446, 382, 200);
        sizes = Choices(Prefs.Sizes.Select(k => k + "%").ToArray(), 446, 404, 282, k => SetSize(Prefs.Sizes[k]));
        Caption("These are for all your mods. To change just one,", 446, 450, 290);
        Caption("open Mods and click it.", 446, 468, 290);

        square.Set(accent); hue.Hue = square.Hue;
        SetHex(accent);
    }

    Button[] Choices(string[] names, int x, int y, int width, Action<int> pick)
    {
        int w = (width - 8 * (names.Length - 1)) / names.Length;
        return names.Select((name, i) =>
        {
            var b = Btn(name, () => pick(i));
            Put(b, x + i * (w + 8), y, w, 34);
            return b;
        }).ToArray();
    }

    // The real keystrokes mod with W and D pressed, and the crosshair.
    void DrawPreview(object sender, PaintEventArgs e)
    {
        var g = e.Graphics;
        var sky = Color.FromArgb(120, 170, 215);
        Ui.Box(g, new RectangleF(0, 0, preview.Width, preview.Height), 14 * S, sky, sky, S);
        g.TextRenderingHint = TextRenderingHint.AntiAlias;
        g.ScaleTransform(S * 0.95f, S * 0.95f);
        g.TranslateTransform(20, 20);
        bool w = down['W'], d = down['D'];
        down['W'] = down['D'] = true;
        DrawKeys(g);
        down['W'] = w; down['D'] = d;
        g.TranslateTransform(0, 212);
        Pill(g, "cps", "8 | 0 CPS");
        g.TranslateTransform(198, -106);
        DrawCross(g);
    }

    void SetHex(Color c)
    {
        settingHex = true;
        hex.Text = "#" + c.R.ToString("X2") + c.G.ToString("X2") + c.B.ToString("X2");
        settingHex = false;
    }

    void UseColor(Color c, bool moveHandles)
    {
        if (moveHandles)
        {
            square.Set(c); hue.Hue = square.Hue; hue.Invalidate();
            c = ColorField.FromHsv(square.Hue, square.Sat, square.Val); // applies the brightness limit
        }
        prefs.Accent = c;
        if (!hex.Focused) SetHex(c); // not while you are typing a code
        ApplyAccent();
    }

    void SetSize(int percent)
    {
        // Mods you haven't moved stay stacked neatly; ones you have moved stay put.
        var atHome = mods.Where(m => m.Pos == Home(m)).ToList();
        prefs.Size = percent;
        foreach (var m in atHome) m.Pos = Home(m);
        ApplyAccent();
    }

    static bool IsAdmin()
    {
        using (var id = WindowsIdentity.GetCurrent()) return new WindowsPrincipal(id).IsInRole(WindowsBuiltInRole.Administrator);
    }

    // False means the FPS counter can't run right now.
    bool StartFps()
    {
        int err = Fps.Start();
        if (err == 0) return true;
        if (err != 5) { Say("Couldn't start the FPS counter (Windows error " + err + ")."); return false; }
        if (MessageBox.Show(this, "Windows only shares FPS with apps running as administrator.\n\nRestart Cito Client as administrator?", "FPS counter", MessageBoxButtons.YesNo) != DialogResult.Yes) return false;
        Save();
        try
        {
            Process.Start(new ProcessStartInfo(Application.ExecutablePath, "restart") { UseShellExecute = true, Verb = "runas" });
            Close();
            return true;
        }
        catch (System.ComponentModel.Win32Exception) { Say("The FPS counter stays off without administrator."); return false; }
    }

    void Save()
    {
        try { Store.Save(games, mods, prefs); }
        catch (Exception ex) { if (!(ex is IOException || ex is UnauthorizedAccessException)) throw; Say("Couldn't save your settings: " + ex.Message); }
    }

    const string HomeText = "Tap Right Shift in Roblox to open or hide this menu. Mods hide in chat and outside games. Keep Cito Client running.";

    protected override void OnShown(EventArgs e)
    {
        base.OnShown(e);
        Activate();
        int yes = 1;
        Native.DwmSetWindowAttribute(Handle, 20, ref yes, 4);       // dark title bar (Windows ignores this if it is too old)
        foreach (var l in new[] { list, friendList }) Native.SetWindowTheme(l.Handle, "DarkMode_Explorer", null); // dark scroll bars
        Program.Log("Menu shown at " + Bounds);
        if (Shaders.Start()) Native.MagShowSystemCursor(true); // in case Cito was killed while the cursor was hidden
        ClaimSpareKey();
        Say(HomeText);
        ticker = new System.Windows.Forms.Timer { Interval = 15 };
        ticker.Tick += (s, a) => Tick();
        ticker.Start();
        var shader = mods.Find(m => m.Key == "shader");
        if (shader.On && !Shaders.Start()) shader.Toggle.Checked = false;
        var fps = mods.Find(m => m.Key == "fps");
        if (fps.On && !StartFps()) fps.Toggle.Checked = false;
    }

    protected override void OnFormClosed(FormClosedEventArgs e) { fastTimer = false; Program.Log("Looked for chat " + chatLooks + " times, average " + chatTotal / Math.Max(1, chatLooks) + " ms, slowest " + chatSlowest + " ms"); Media.Wanted = false; Save(); Shaders.Stop(); Fps.Stop(); base.OnFormClosed(e); }

    // Windows only lets an app come in front of a game in answer to its own hotkey, and Shift alone can't be one.
    // So Right Shift presses a spare key that Windows hands to Cito alone. The game never gets it.
    int spareKey;
    void ClaimSpareKey()
    {
        for (int vk = 0x87; vk >= 0x84 && spareKey == 0; vk--) // F24 down to F21
            if (Native.RegisterHotKey(Handle, 1, 0x4000, vk)) spareKey = vk;
        if (spareKey == 0) Program.Log("No spare key was free, so the menu may open behind the game.");
    }
    void MenuKeyTapped(bool menuInFront)
    {
        if (menuInFront || spareKey == 0) { ToggleMenu(menuInFront); return; }
        Native.keybd_event((byte)spareKey, 0, 0, IntPtr.Zero);
        Native.keybd_event((byte)spareKey, 0, 2, IntPtr.Zero);
    }
    protected override void WndProc(ref Message m)
    {
        if (m.Msg == 0x312) ToggleMenu(Native.GetForegroundWindow() == Handle);
        base.WndProc(ref m);
    }

    DateTime lastToggle;
    void ToggleMenu(bool menuInFront)
    {
        if ((DateTime.Now - lastToggle).TotalMilliseconds < 250) return; // one tap, one change
        lastToggle = DateTime.Now;
        if (WindowState != FormWindowState.Minimized && (menuInFront || TopMost))
        {
            TopMost = false;
            WindowState = FormWindowState.Minimized;
            if (robloxWindow != IntPtr.Zero) Native.SetForegroundWindow(robloxWindow);
            return;
        }
        WindowState = FormWindowState.Normal;
        bool focused = Native.SetForegroundWindow(Handle);
        TopMost = true;
        if (!focused) Program.Log("Windows kept the focus in the game.");
    }

    // Opens on release, and only if no new key was pressed meanwhile (holding W is fine), so typing capitals with Right Shift doesn't trigger it.
    void CheckMenuKey(bool active, bool menuInFront)
    {
        bool d = active && (Native.GetAsyncKeyState(0xA1) & 0x8000) != 0;
        if (d)
        {
            bool start = !menuKey;
            if (start) menuTap = true;
            for (int k = 1; k < 255; k++)
            {
                if (k == 0x10 || k == 0xA1) continue;
                bool pressed = (Native.GetAsyncKeyState(k) & 0x8000) != 0;
                if (start) heldBefore[k] = pressed;
                else if (pressed && !heldBefore[k]) menuTap = false;
            }
        }
        bool open = !d && menuKey && menuTap && active;
        menuKey = d;
        if (open) MenuKeyTapped(menuInFront);
    }

    void UpdateStats(DateTime now)
    {
        if (now >= nextPc)
        {
            nextPc = now.AddSeconds(1);
            long i, k, u;
            var mem = new Native.MEMORY { Size = 64 };
            if (Native.GetSystemTimes(out i, out k, out u) && Native.GlobalMemoryStatusEx(ref mem))
            {
                long total = k + u - busy; // kernel time already includes idle time
                if (busy != 0 && total > 0) pc = "CPU " + (100 - 100 * (i - idle) / total) + "%  RAM " + mem.Load + "%";
                idle = i; busy = k + u;
            }
        }
        if (now >= nextPing && !pinging && mods.Find(m => m.Key == "ping").On)
        {
            nextPing = now.AddSeconds(2);
            pinging = true;
            var p = new Ping();
            p.PingCompleted += (s, e) =>
            {
                ping = e.Error == null && !e.Cancelled && e.Reply.Status == IPStatus.Success ? "Ping " + e.Reply.RoundtripTime + " ms" : "Ping --";
                pinging = false;
                p.Dispose();
            };
            p.SendAsync("1.1.1.1", 1500, null);
        }
    }

    void Tick()
    {
        Action done;
        while (finished.TryDequeue(out done)) done();
        int pid;
        IntPtr fg = Native.GetForegroundWindow();
        Native.GetWindowThreadProcessId(fg, out pid);
        if (moving && pid == ownPid) lastInEdit = DateTime.Now;
        if (moving && (DateTime.Now - lastInEdit).TotalMilliseconds > 400) StopMoving(false); // you switched to another app
        if (pid != lastPid) { lastPid = pid; robloxFront = IsRoblox(pid); }
        lastIsRoblox = robloxFront && !AtHome(fg);
        if (robloxFront && !lastIsRoblox) inGame = false; // left the game, so the next one is a new session
        if (lastIsRoblox && (!inGame || pid != robloxPid)) { inGame = true; robloxPid = pid; sessionStart = DateTime.Now; chatOpen = chatSeen = false; chatChecked = DateTime.MinValue; Fps.Reset(pid); playing = prefs.Recents.FirstOrDefault(x => (sessionStart - x.When).TotalMinutes < 3); }
        if (robloxFront) robloxWindow = fg;
        // Mods show only in a Roblox game while its chat is closed, which includes the menu opened on top of it, or while you are moving them.
        bool overRoblox = fg == Handle && TopMost && Native.IsWindow(robloxWindow) && !Native.IsIconic(robloxWindow) && !AtHome(robloxWindow);
        CheckChat();
        bool show = (lastIsRoblox || overRoblox) && !chatOpen || moving;

        CheckMenuKey(robloxFront || fg == Handle, fg == Handle);

        // Keys are only looked at while the mods are showing, and are never saved.
        var now = DateTime.Now;
        foreach (int k in Watched)
        {
            bool d = show && (Native.GetAsyncKeyState(k) & 0x8000) != 0;
            if (d && !down[k]) { if (k == 1) left.Add(now); if (k == 2) right.Add(now); }
            down[k] = d;
        }
        if (show) UpdateStats(now);
        RunMods(now, lastIsRoblox, lastIsRoblox || overRoblox);
        left.RemoveAll(t => (now - t).TotalSeconds >= 1);
        right.RemoveAll(t => (now - t).TotalSeconds >= 1);

        bool shaded = (lastIsRoblox || overRoblox) && mods.Find(m => m.Key == "shader").On;
        Shaders.Apply(shaded ? prefs.Shader : -1, prefs.Strength);
        Native.RECT client;
        if (shaded && Native.GetClientRect(robloxWindow, out client) && client.R > 0 && client.B > 0)
        {
            shade.Size = new Size(client.R, client.B);
            shade.Pos = CenterOf(robloxWindow, shade.Size);
            shade.Win.Refresh(false);
        }
        if (shade.Win.Visible != shaded) shade.Win.Visible = shaded; // before the mods, so they stay above it
        bool telling = now < toastUntil && lastIsRoblox;
        if (telling)
        {
            var middle = CenterOf(robloxWindow, toast.Win.PixelSize);
            var o = new Native.POINT();
            Native.ClientToScreen(robloxWindow, ref o);
            toast.Pos = new Point(middle.X, o.Y + P(80));
            toast.Win.Refresh(false);
        }
        if (toast.Win.Visible != telling) toast.Win.Visible = telling;
        foreach (var m in mods.Where(k => k.Win != null))
        {
            bool vis = m.On && show;
            if (vis && m.Centered) m.Pos = CenterOf(lastIsRoblox ? fg : overRoblox || RobloxOpen ? robloxWindow : IntPtr.Zero, m.Win.PixelSize);
            if (vis) m.Win.Refresh(moving);
            if (m.Win.Visible != vis) m.Win.Visible = vis;
        }
        if (!fastTimer || !lastIsRoblox) MovePointer(lastIsRoblox); // FollowScreen does it otherwise
    }

    // Every look at the screen can hold up a frame, so it looks right after a click by the button or the / key, and otherwise only every 5 seconds in the first minute and every 30 after.
    void CheckChat()
    {
        Native.RECT r;
        var o = new Native.POINT();
        if (!lastIsRoblox || !Native.GetClientRect(robloxWindow, out r) || !Native.ClientToScreen(robloxWindow, ref o)) return;
        var now = DateTime.Now;
        // Any bit set, not only the held-down one, so a click quicker than one tick still counts.
        bool click = Native.GetAsyncKeyState(1) != 0 && new Rectangle(o.X, o.Y, (int)(260 * S), (int)(60 * S)).Contains(Cursor.Position);
        if (click || Native.GetAsyncKeyState(0xBF) != 0) chatWatchUntil = now.AddSeconds(1);
        bool soon = now < chatWatchUntil || chatSeen != chatOpen; // or the last look saw a change, which needs a second look
        if (chatBusy || (now - chatChecked).TotalMilliseconds < (soon ? 60 : (now - sessionStart).TotalMinutes < 1 ? 5000 : 30000)) return;
        var from = new Point(o.X + (int)(Chat.Area.X * S), o.Y + (int)(Chat.Area.Y * S));
        var covered = Rectangle.Empty;
        if (pointer.Win.Visible) { covered = new Rectangle(pointer.Pos, pointer.Win.PixelSize); covered.Offset(-from.X, -from.Y); covered.Inflate(6, 6); }
        if (Chat.Blocked(S, covered)) { if (soon) chatWatchUntil = now.AddSeconds(1); return; } // look once the cursor moves off
        chatBusy = true;
        chatChecked = now;
        ThreadPool.QueueUserWorkItem(_ =>
        {
            bool? open = null;
            var took = Stopwatch.StartNew();
            try
            {
                using (var b = new Bitmap((int)(Chat.Area.Width * S), (int)(Chat.Area.Height * S)))
                using (var g = Graphics.FromImage(b)) { g.CopyFromScreen(from, Point.Empty, b.Size); open = Chat.IsOpen(b, S, covered); }
            }
            catch (System.ComponentModel.Win32Exception) { } // the lock screen or an admin prompt is up
            took.Stop();
            finished.Enqueue(() =>
            {
                chatBusy = false;
                chatLooks++;
                chatTotal += took.ElapsedMilliseconds;
                chatSlowest = Math.Max(chatSlowest, took.ElapsedMilliseconds);
                if (open == null) return;
                if (open == chatSeen && chatOpen != chatSeen) { chatOpen = chatSeen; chatWatchUntil = DateTime.MinValue; } // the same twice in a row, so one odd picture changes nothing
                chatSeen = open.Value;
            });
        });
    }

    void MovePointer(bool inGame)
    {
        bool used = inGame && (prefs.Pointer != Pointers.Default || prefs.LockPointer != Pointers.Default);
        if (used != fastTimer)
        {
            fastTimer = used;
            if (used) new Thread(FollowScreen) { IsBackground = true }.Start();
        }
        shownPointer = Pointers.Default;
        Native.RECT r;
        var o = new Native.POINT();
        if (used && Native.GetClientRect(robloxWindow, out r) && Native.ClientToScreen(robloxWindow, ref o))
        {
            var at = Cursor.Position;
            // In shift lock and first person, Roblox pins the mouse to one pixel in the middle. Turning the camera pins it too, but not there.
            Native.RECT pin;
            locked = Native.GetClipCursor(out pin) && pin.R - pin.L <= 2 && pin.B - pin.T <= 2
                && Math.Abs(pin.L - o.X - r.R / 2) <= 3 * S && Math.Abs(pin.T - o.Y - r.B / 2) <= 3 * S;
            if (new Rectangle(o.X, o.Y, r.R, r.B).Contains(at)) shownPointer = locked ? prefs.LockPointer : prefs.Pointer;
            if (shownPointer != Pointers.Default)
            {
                var tip = Pointers.Tip(shownPointer, prefs.UploadAtCorner && !locked);
                float k = prefs.PointerSize * S / 64;
                pointer.Size = new Size(prefs.PointerSize, prefs.PointerSize);
                pointer.Pos = new Point((int)Math.Round(at.X - tip.X * k), (int)Math.Round(at.Y - tip.Y * k));
                pointer.Win.Refresh(false);
            }
        }
        bool vis = shownPointer != Pointers.Default;
        if (pointer.Win.Visible != vis) pointer.Win.Visible = vis;
        Shaders.HideCursor(vis);
    }

    // Moves the cursor once per screen refresh, so it keeps up with the mouse.
    void FollowScreen()
    {
        while (fastTimer)
        {
            if (Native.DwmFlush() != 0) Thread.Sleep(8);
            if (Interlocked.Exchange(ref moveWaiting, 1) == 1) continue;
            try { BeginInvoke((Action)(() => { moveWaiting = 0; if (fastTimer) MovePointer(lastIsRoblox); })); }
            catch (InvalidOperationException) { return; } // Cito is closing
        }
    }

    // Roblox's home screen draws its own title bar inside the window. In a game, Windows draws it above.
    // shortcut: in full screen (F11) neither has a title bar, so that always counts as a game.
    bool AtHome(IntPtr h)
    {
        Native.RECT w;
        var o = new Native.POINT();
        return (Native.GetWindowLong(h, -16) & 0xC00000) == 0xC00000 && Native.GetWindowRect(h, out w) && Native.ClientToScreen(h, ref o) && o.Y - w.T < 20 * S;
    }

    static bool IsRoblox(int pid)
    {
        try { using (var p = Process.GetProcessById(pid)) return p.ProcessName.Equals("RobloxPlayerBeta", StringComparison.OrdinalIgnoreCase); } // the game, not Studio
        catch (ArgumentException) { return false; }          // it closed in between
        catch (InvalidOperationException) { return false; }
    }

    static Point CenterOf(IntPtr h, Size size)
    {
        var b = Screen.PrimaryScreen.Bounds;
        var c = new Point(b.X + b.Width / 2, b.Y + b.Height / 2);
        Native.RECT r;
        if (h != IntPtr.Zero && Native.GetClientRect(h, out r))
        {
            var p = new Native.POINT { X = r.R / 2, Y = r.B / 2 };
            Native.ClientToScreen(h, ref p);
            c = new Point(p.X, p.Y);
        }
        return new Point(c.X - size.Width / 2, c.Y - size.Height / 2);
    }

    // ---- Mods ----
    // Input and timing for the mods that do more than draw. inGame means Roblox itself is in front.
    readonly Dictionary<int, float> press = Watched.ToDictionary(k => k, k => 0f); // how far down each key is drawn
    readonly List<int> cpsHistory = new List<int>();
    DateTime nextSample, lastCounted, nextSaved;
    readonly Dictionary<int, bool> hotkeys = new Dictionary<int, bool>();
    static readonly string[] ShotKeyNames = { "F2", "F3", "Insert", "Home" };
    static readonly int[] ShotKeys = { 0x71, 0x72, 0x2D, 0x24 };
    Recent playing; // the game this session was started with, if Play started it
    Image lastShot;
    bool drawingPreview, shooting;

    void RunMods(DateTime now, bool inGame, bool withRoblox)
    {
        foreach (int k in Watched) press[k] = Math.Max(0, Math.Min(1, press[k] + (down[k] ? 0.34f : -0.2f)));
        if (now >= nextSample)
        {
            nextSample = now.AddMilliseconds(250);
            int cps = Math.Max(left.Count, right.Count);
            cpsHistory.Add(cps);
            if (cpsHistory.Count > 60) cpsHistory.RemoveAt(0);
            if (inGame && Find("record").On && cps > prefs.BestCps) { prefs.BestCps = cps; Save(); }
            if (editPage.Visible && edited != null && edited.State != null)
            {
                var state = edited.State();
                if (state != editDrawn) { editDrawn = state; editPreview.Invalidate(); }
            }
        }

        // A gap means Cito or the PC was asleep, so it doesn't count.
        if (withRoblox && Find("time").On && (now - lastCounted).TotalSeconds < 5)
            prefs.AddTime(now, playing == null ? "0" : playing.Id, playing == null ? "Other games" : playing.Name, (now - lastCounted).TotalSeconds);
        lastCounted = now;
        if (withRoblox && now >= nextSaved) { nextSaved = now.AddMinutes(1); Save(); }

        bool music = Find("playing").On;
        if (!Media.Failed || !music) Media.Wanted = music;
        if (Tapped(ShotKeys[Find("shot").Show], inGame) && Find("shot").On) TakeShot(now);
        if (Tapped(0x75, inGame) && music) Media.Press("SkipPrevious");
        if (Tapped(0x76, inGame) && music) Media.Press("TogglePlayPause");
        if (Tapped(0x77, inGame) && music) Media.Press("SkipNext");
    }

    // True once each time the key goes down in Roblox.
    bool Tapped(int key, bool inGame)
    {
        bool was, d = inGame && (Native.GetAsyncKeyState(key) & 0x8000) != 0;
        hotkeys.TryGetValue(key, out was);
        hotkeys[key] = d;
        return d && !was;
    }

    static string ShotFolder { get { return Path.Combine(Environment.GetFolderPath(Environment.SpecialFolder.MyPictures), "Cito"); } }

    void TakeShot(DateTime now)
    {
        Native.RECT r;
        var o = new Native.POINT();
        if (shooting || !Native.GetClientRect(robloxWindow, out r) || r.R <= 0 || r.B <= 0 || !Native.ClientToScreen(robloxWindow, ref o)) return;
        shooting = true;
        ThreadPool.QueueUserWorkItem(_ =>
        {
            Bitmap shot = null;
            string problem = null;
            try
            {
                shot = new Bitmap(r.R, r.B, PixelFormat.Format24bppRgb);
                using (var g = Graphics.FromImage(shot)) g.CopyFromScreen(o.X, o.Y, 0, 0, shot.Size);
                Directory.CreateDirectory(ShotFolder);
                shot.Save(Path.Combine(ShotFolder, "Cito " + now.ToString("yyyy-MM-dd HH.mm.ss.f") + ".png"), ImageFormat.Png);
            }
            catch (Exception ex) { problem = ex.Message; Program.Log("Screenshot: " + ex.Message); }
            finished.Enqueue(() =>
            {
                shooting = false;
                Toast(problem == null ? "Screenshot saved" : "Couldn't save the screenshot");
                if (problem == null) { if (lastShot != null) lastShot.Dispose(); lastShot = shot; if (edited != null && edited.Key == "shot") editPreview.Invalidate(); }
            });
        });
    }

    void Toast(string text) { toastText = text; toastUntil = DateTime.Now.AddSeconds(1.8); }

    void OpenShots()
    {
        try { Directory.CreateDirectory(ShotFolder); Process.Start("explorer.exe", "\"" + ShotFolder + "\""); }
        catch (Exception ex) { Say("Couldn't open the folder: " + ex.Message); }
    }

    // How big a mod is depends on what it shows.
    static void FitSize(Mod m) { if (m.Key == "keys") m.Size = new Size(160, m.Show == 2 ? 103 : m.Show == 1 ? 153 : 204); }

    Color HiOf(Mod m) { return m.Tint.IsEmpty ? accent : m.Tint; }
    static Color InkOf(Mod m) { return m.Tint.IsEmpty ? Color.White : m.Tint; }

    string CpsText()
    {
        int show = Find("cps").Show;
        return show == 1 ? left.Count + " CPS" : show == 2 ? right.Count + " CPS" : left.Count + " | " + right.Count + " CPS";
    }
    string ClockText() { return Find("clock").Show == 1 ? DateTime.Now.ToLongTimeString() : DateTime.Now.ToShortTimeString(); }
    static string Span(double seconds) { int m = (int)(seconds / 60); return m < 60 ? m + "m" : m / 60 + "h " + m % 60 + "m"; }
    string PlayedText() { return "Today " + Span(prefs.PlayedOn(DateTime.Today)); }

    void DrawKeys(Graphics g)
    {
        var m = Find("keys");
        Action<string, int, float, float, float, float> key = (text, vk, x, y, w, h) =>
            Keycaps.Draw(g, m.Style, text, new RectangleF(x, y, w, h), drawingPreview ? vk == 'W' || vk == 'D' ? 1 : 0 : press[vk], HiOf(m), m.BackAlpha);
        key("W", 'W', 55, 2, 50, 48);
        key("A", 'A', 2, 53, 50, 48); key("S", 'S', 55, 53, 50, 48); key("D", 'D', 108, 53, 50, 48);
        if (m.Show == 0) { key("LMB", 1, 2, 104, 76, 48); key("RMB", 2, 82, 104, 76, 48); }
        if (m.Show < 2) key("SPACE", 0x20, 2, m.Show == 0 ? 155 : 104, 156, 46);
    }

    static readonly StringFormat OneLine = new StringFormat { Trimming = StringTrimming.EllipsisCharacter, FormatFlags = StringFormatFlags.NoWrap };

    void DrawRecord(Graphics g)
    {
        var m = Find("record");
        using (var path = Ui.Round(new RectangleF(2, 2, 156, 86), 15)) using (var b = new SolidBrush(Color.FromArgb(m.BackAlpha, Ui.Bg))) g.FillPath(b, path);
        using (var f = Ui.Px(15, FontStyle.Bold)) Words(g, "Best " + prefs.BestCps + " CPS", f, Color.White, new RectangleF(12, 8, 140, 22), OneLine, m.Back);
        var now = drawingPreview && cpsHistory.All(k => k == 0) ? Enumerable.Range(0, 60).Select(i => (int)(5 + 4 * Math.Sin(i / 5.0))).ToList() : cpsHistory;
        if (now.Count < 2) return;
        float top = Math.Max(10, Math.Max(prefs.BestCps, now.Max()));
        var line = now.Select((v, i) => new PointF(14 + (i + 60 - now.Count) * 132f / 59, 78 - v / top * 42)).ToArray();
        using (var path = new GraphicsPath())
        {
            path.AddLines(line);
            path.AddLine(line.Last().X, 79, line[0].X, 79);
            path.CloseFigure();
            using (var b = new SolidBrush(Color.FromArgb(70, HiOf(m)))) g.FillPath(b, path);
        }
        using (var pen = new Pen(HiOf(m), 2.2f) { LineJoin = LineJoin.Round }) g.DrawLines(pen, line);
    }

    string PlayingState()
    {
        var s = Media.Now;
        return s.Title + "\t" + s.Artist + "\t" + s.Playing + "\t" + (int)(Media.Part(s, DateTime.UtcNow) * 200) + Media.Failed;
    }

    void DrawPlaying(Graphics g)
    {
        var m = Find("playing");
        var s = Media.Now;
        if (s.Title == "")
        {
            if (!drawingPreview && !moving) return; // no music, so nothing in the way
            s = new Media.Song { Title = Media.Failed ? "Windows didn't answer" : "Your song", Artist = "Shows here when music plays", Position = 1, Length = 3, Playing = true };
        }
        using (var path = Ui.Round(new RectangleF(2, 2, 236, 56), 15)) using (var b = new SolidBrush(Color.FromArgb(m.BackAlpha, Ui.Bg))) g.FillPath(b, path);
        var hi = HiOf(m);
        using (var b = new SolidBrush(hi)) g.FillEllipse(b, 11, 13, 32, 32);
        using (var b = new SolidBrush(Ui.On(hi)))
            if (s.Playing) { g.FillRectangle(b, 21.5f, 22, 4, 14); g.FillRectangle(b, 28.5f, 22, 4, 14); }
            else g.FillPolygon(b, new[] { new PointF(22.5f, 21), new PointF(22.5f, 37), new PointF(35, 29) });
        using (var f = Ui.Px(14, FontStyle.Bold)) Words(g, s.Title, f, Color.White, new RectangleF(50, 7, 182, 20), OneLine, m.Back);
        using (var f = Ui.Px(12, FontStyle.Regular)) Words(g, s.Artist, f, Color.FromArgb(215, 220, 230), new RectangleF(50, 26, 182, 17), OneLine, m.Back);
        using (var b = new SolidBrush(Color.FromArgb(90, 255, 255, 255))) g.FillRectangle(b, 52, 47, 176, 3);
        using (var b = new SolidBrush(hi)) g.FillRectangle(b, 52, 47, (float)(176 * Media.Part(s, DateTime.UtcNow)), 3);
    }

    void Pill(Graphics g, string key, string text)
    {
        var m = Find(key);
        using (var path = Ui.Round(new RectangleF(2, 2, 156, 30), 15)) using (var b = new SolidBrush(Color.FromArgb(m.BackAlpha, Ui.Bg))) g.FillPath(b, path);
        using (var f = Ui.Px(text.Length > 13 ? 13 : 16, FontStyle.Bold))
        using (var sf = new StringFormat { Alignment = StringAlignment.Center, LineAlignment = StringAlignment.Center, FormatFlags = StringFormatFlags.NoWrap })
            Words(g, text, f, InkOf(m), new RectangleF(2, 2, 156, 30), sf, m.Back);
    }

    // With little or no background, a dark shadow keeps the words readable.
    static void Words(Graphics g, string text, Font f, Color ink, RectangleF r, StringFormat sf, int back)
    {
        if (back < 2) using (var b = new SolidBrush(Color.FromArgb(170, 0, 0, 0))) g.DrawString(text, f, b, new RectangleF(r.X + 1, r.Y + 1.5f, r.Width, r.Height), sf);
        using (var b = new SolidBrush(ink)) g.DrawString(text, f, b, r, sf);
    }
    string TimerText()
    {
        var t = robloxPid == 0 ? TimeSpan.Zero : DateTime.Now - sessionStart;
        return (int)t.TotalHours + t.ToString(@"\:mm\:ss");
    }

    static string BatteryText()
    {
        var p = SystemInformation.PowerStatus;
        if (p.BatteryChargeStatus.HasFlag(BatteryChargeStatus.NoSystemBattery) || p.BatteryLifePercent > 1) return "No battery";
        return "Battery " + (int)Math.Round(p.BatteryLifePercent * 100) + "%" + (p.PowerLineStatus == PowerLineStatus.Online ? " +" : "");
    }

    void DrawNote(Graphics g)
    {
        using (var path = Ui.Round(new RectangleF(2, 2, 196, 86), 15)) using (var b = new SolidBrush(Color.FromArgb(Find("note").BackAlpha, Ui.Bg))) g.FillPath(b, path);
        using (var f = Ui.Px(15, FontStyle.Bold)) using (var sf = new StringFormat { Trimming = StringTrimming.EllipsisWord })
            Words(g, prefs.Note, f, InkOf(Find("note")), new RectangleF(12, 11, 178, 70), sf, Find("note").Back);
    }

    static void Box(Graphics g, string text, RectangleF r, Color back, Color ink, float size)
    {
        using (var path = Ui.Round(r, 15)) using (var b = new SolidBrush(back)) g.FillPath(b, path);
        using (var f = Ui.Px(size, FontStyle.Bold)) using (var b = new SolidBrush(ink))
        using (var sf = new StringFormat { Alignment = StringAlignment.Center, LineAlignment = StringAlignment.Center, FormatFlags = StringFormatFlags.NoWrap })
            g.DrawString(text, f, b, r, sf);
    }

    void DrawCross(Graphics g)
    {
        foreach (bool outline in new[] { true, false })
            using (var pen = new Pen(outline ? Color.FromArgb(170, 0, 0, 0) : HiOf(Find("cross")), outline ? 5 : 2.5f)) using (var b = new SolidBrush(pen.Color))
            {
                float o = outline ? 1.2f : 0;
                if (prefs.Cross == 1) { g.FillEllipse(b, 17 - o, 17 - o, 6 + 2 * o, 6 + 2 * o); continue; }
                if (prefs.Cross == 2) { g.DrawEllipse(pen, 9, 9, 22, 22); continue; }
                g.DrawLine(pen, 20, 7 - o, 20, 15 + o); g.DrawLine(pen, 20, 25 - o, 20, 33 + o);
                g.DrawLine(pen, 7 - o, 20, 15 + o, 20); g.DrawLine(pen, 25 - o, 20, 33 + o, 20);
            }
    }
}

static class Program
{
    // One small log next to the app, replaced on each start, so a failed start can be explained.
    public static void Log(string text, bool fresh = false)
    {
        try
        {
            var path = Path.Combine(AppDomain.CurrentDomain.BaseDirectory, "CitoClient-log.txt");
            text = DateTime.Now + "  " + text + Environment.NewLine;
            if (fresh) File.WriteAllText(path, text); else File.AppendAllText(path, text);
        }
        catch (IOException) { } catch (UnauthorizedAccessException) { }
    }

    [STAThread]
    static void Main(string[] args)
    {
        Log("Starting 1.0, .NET " + Environment.Version + ", " + Environment.OSVersion, true);
        try { Run(args); }
        catch (Exception ex)
        {
            Shaders.Stop();
            Log(ex.ToString());
            MessageBox.Show("Cito Client couldn't start:\n\n" + ex.Message + "\n\nDetails are in CitoClient-log.txt.", "Cito Client");
        }
        finally { Shaders.Stop(); } // never leave the mouse hidden or the colors changed
    }

    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    static void Run(string[] args)
    {
        bool first;
        using (var mutex = new Mutex(true, "CitoClientRunning", out first))
        {
            // After "restart as administrator", wait for the old copy to finish closing.
            if (!first && args.Length > 0)
                try { first = mutex.WaitOne(5000); } catch (AbandonedMutexException) { first = true; }
            if (!first) { Log("Already running"); MessageBox.Show("Cito Client is already open. Check your taskbar or tap Right Shift in Roblox.", "Cito Client"); return; }
            Native.SetProcessDPIAware();
            ServicePointManager.SecurityProtocol = SecurityProtocolType.Tls12; // the .NET 4.5 default is too old for Roblox
            Application.EnableVisualStyles();
            Application.SetCompatibleTextRenderingDefault(false);
            Application.Run(new MainForm());
        }
    }
}
