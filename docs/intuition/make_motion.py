"""Run python make_motion.py with Pillow installed to animate two sign decoders."""
from functools import lru_cache
from pathlib import Path

from PIL import Image, ImageDraw, ImageFont

SIZE = (840, 420)
S = 2
NAVY, TEXT, MUTED = "#0B192B", "#F8F3E7", "#A9BDCF"
TEAL, GOLD, CORAL = "#48DACA", "#FFC85C", "#FF8176"
GRID, PANEL = "#304760", "#162C44"


@lru_cache(None)
def font(size, bold=False):
    for name in (("segoeuib.ttf", "DejaVuSans-Bold.ttf") if bold else
                 ("segoeui.ttf", "DejaVuSans.ttf")):
        try:
            return ImageFont.truetype(name, S * size)
        except OSError:
            pass
    return ImageFont.load_default(size=S * size)


def point(x, y):
    return round(S * x), round(S * y)


def label(d, xy, text, size=17, color=TEXT, anchor="lm", bold=False):
    d.text(point(*xy), text, font=font(size, bold), fill=color, anchor=anchor)


def line(d, xy, color=GRID, width=1):
    d.line([point(*p) for p in xy], fill=color, width=round(width * S), joint="curve")


def disk(d, xy, radius, color, outline=None, width=1):
    x, y = xy
    d.ellipse([point(x - radius, y - radius), point(x + radius, y + radius)],
              fill=color, outline=outline, width=round(S * width))


def canvas():
    im = Image.new("RGB", point(*SIZE), NAVY)
    d = ImageDraw.Draw(im)
    line(d, [(32, 68), (808, 68)])
    return im, d


# A fixed palette keeps stationary artwork stable across frames.
@lru_cache(None)
def palette():
    colors = []
    for fg in (TEXT, MUTED, TEAL, GOLD, CORAL, GRID, PANEL):
        for bg in (NAVY, PANEL):
            front, back = bytes.fromhex(fg[1:]), bytes.fromhex(bg[1:])
            for k in range(17):
                colors.extend(round((a * k + b * (16 - k)) / 16)
                              for a, b in zip(front, back))
    p = Image.new("P", (1, 1))
    p.putpalette(colors)
    return p


def indexed(im):
    return im.resize(SIZE, Image.Resampling.LANCZOS).quantize(
        palette=palette(), dither=Image.Dither.NONE)


def save(frames, duration):
    frames[0].save(Path(__file__).with_name("motion.gif"), save_all=True,
                   append_images=frames[1:], duration=duration, loop=0,
                   optimize=True, disposal=1)


# Symmetric counters with all acceptance probabilities one. A tie means 1.
TRUTH = "00000000011111111"
SENSOR = "00010000011111111"
STEPS = 8


def trajectory(n):
    states = [-n]
    for reading in SENSOR:
        move = 1 if reading == "1" else -1
        states.append(max(-n, min(n, states[-1] + move)))
    return states


COUNTS = {n: trajectory(n) for n in (1, 3)}
assert len(TRUTH) == len(SENSOR)
for size, expected in [(1, [4]), (3, [10, 11])]:
    mistakes = [i for i, (state, truth) in enumerate(zip(COUNTS[size][1:], TRUTH), 1)
                if (state >= 0) != (truth == "1")]
    assert mistakes == expected


def tile(d, x, y, w, h, shade, border=None):
    d.rounded_rectangle([point(x - w / 2, y - h / 2), point(x + w / 2, y + h / 2)],
                        radius=7 * S, fill=shade, outline=border, width=2 * S)


def draw(frame):
    im, d = canvas()
    k, sub = divmod(frame, STEPS)
    t = min(1.0, max(0, (sub - 1) / (STEPS - 3)))
    t = t * t * (3 - 2 * t)
    # First slide the cursor to the reading, then make the update.
    reading = k + 1 if sub >= 2 or k == 0 else k
    label(d, (32, 34), "One sensor, two memories", 26, bold=True)
    label(d, (807, 35), f"Reading  {reading:02d} / {len(TRUTH)}", 19, GOLD, "rm", True)
    def col(j):
        return 175 + 38 * j

    label(d, (33, 118), "Hidden bit", 18, bold=True)
    label(d, (33, 160), "Sensor", 18, bold=True)
    cursor = col(max(0, k - 1 + min(1, sub / 2)))
    tile(d, cursor, 139, 37, 86, GRID, GOLD)
    for j, (truth, obs) in enumerate(zip(TRUTH, SENSOR)):
        x = col(j)
        for y, value in [(118, truth), (160, obs)]:
            active = j < reading
            ink = CORAL if y == 160 and truth != obs else TEAL if value == "1" else TEXT
            tile(d, x, y, 29, 33, ink if active else PANEL)
            label(d, (x, y), value, 18, NAVY if active else MUTED, "mm", True)
    label(d, (col(3), 197), "Glitch", 16, CORAL, "mm", True)
    line(d, [(col(8.5), 92), (col(8.5), 181)], TEAL, 2)
    label(d, (col(8.5), 197), "Real switch", 16, TEAL, "mm", True)

    line(d, [(32, 218), (808, 218)])
    label(d, (34, 241), "Memory", 16, MUTED)
    label(d, (402, 241), "Stored count", 16, MUTED, "mm")
    label(d, (719, 241), "Guess", 16, MUTED, "mm")
    for n, y in [(1, 283), (3, 346)]:
        track = COUNTS[n]
        old, new = track[k:k + 2]
        moved = t
        x = 402 + 64 * (old + moved * (new - old))
        label(d, (34, y), f"{2*n+1} states", 20, TEXT, "lm", True)
        line(d, [(402 - 64 * n, y), (402 + 64 * n, y)], GRID, 4)
        for i in range(-n, n + 1):
            center = 402 + 64 * i
            disk(d, (center, y), 22, PANEL, GRID, 1)
            label(d, (center, y), str(i), 18, MUTED, "mm", True)
        done = moved == 1
        state = new if done else old
        guess = int(state >= 0)
        correct = guess == int(TRUTH[k if done else max(k - 1, 0)])
        shade = TEAL if correct else CORAL
        moving = 0 < moved < 1 and old != new
        disk(d, (x, y), 22, GOLD)
        if not moving:
            label(d, (x, y), str(state), 20, NAVY, "mm", True)
        if moving:
            label(d, (719, y), "Updating", 16, MUTED, "mm")
            continue
        tile(d, 681, y, 42, 42, shade)
        label(d, (681, y), str(guess), 22, NAVY, "mm", True)
        label(d, (715, y), "Right" if correct else "Wrong", 17, shade, "lm", True)
    label(d, (420, 393), "A 0 moves left.  A 1 moves right.  At zero or above, guess 1.",
          17, MUTED, "mm")
    return indexed(im)


if __name__ == "__main__":
    frames = [draw(i) for i in range(len(TRUTH) * STEPS)]
    timing = [50 if (i + 1) % STEPS else 260 for i in range(len(frames))]
    for reading in (4, 10, 11, 12, 17):
        timing[reading * STEPS - 1] = 720
    save(frames, timing)
