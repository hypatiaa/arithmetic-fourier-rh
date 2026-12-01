"""Plot sampled values and exact bin envelopes from the five-switch Sage scan."""
import csv
import json
from pathlib import Path

from PIL import Image, ImageDraw, ImageFont

folder = Path(__file__).resolve().parent
with (folder / "profile.csv").open(newline="") as f:
    rows = [{k: int(v) for k, v in row.items()} for row in csv.DictReader(f)]
summary = json.loads((folder / "results.json").read_text())
start, peak, end = sorted(map(int, summary["checkpoints"]))
assert rows[0]["lo"] == start and rows[-1]["hi"] == end
assert all(a["hi"] + 1 == b["lo"] for a, b in zip(rows, rows[1:]))
assert all(r["A"] - r["B"] == r["V"] for r in rows)
assert min(r["minV"] for r in rows) == summary["extrema"]["V"][0]

W, H, S = 1360, 920, 2
bg, fg, muted, grid = "#101815", "#F3F5EA", "#B5C6B9", "#33453C"
col = {"A": "#6BCBC5", "B": "#FAC478", "V": "#D4EFA0"}
widths = {"A": "#28645F", "B": "#705532", "V": "#5B7244"}
im = Image.new("RGB", (W*S, H*S), bg)
draw = ImageDraw.Draw(im)


def typ(size, bold=False):
    paths = [Path("C:/Windows/Fonts") / ("segoeuib.ttf" if bold else "segoeui.ttf"),
             Path("/usr/share/fonts/truetype/dejavu") / ("DejaVuSans-Bold.ttf" if bold else "DejaVuSans.ttf")]
    return ImageFont.truetype(str(next(p for p in paths if p.exists())), size*S)


def label(x, y, msg, size=18, fill=fg, anchor="lm", bold=False):
    draw.text((round(x*S), round(y*S)), msg, fill=fill, font=typ(size, bold), anchor=anchor)


def line(points, fill, weight=1):
    draw.line([(round(x*S), round(y*S)) for x, y in points], fill=fill, width=round(weight*S))


def marker(x, y, fill):
    r = 4.6
    draw.ellipse(((x-r)*S, (y-r)*S, (x+r)*S, (y+r)*S), fill=fill, outline=bg, width=2*S)


def number(n):
    return f"{n:,}".replace("-", "−")


L, R = 118, W-67
xpos = lambda x: L+(R-L)*(x-start)/(end-start)
values = {}
for x, ((ap, an), (bp, bn)) in summary["checkpoints"].items():
    values[int(x)] = {"A": ap-an, "B": bp-bn, "V": (ap-an)-(bp-bn)}
assert values[start]["V"] == values[end]["V"] == 0 and values[peak]["V"] == -2739

label(44, 41, "The 5-switch across the longest untwisted excursion", 34, bold=True)
label(46, 86, "Signed Möbius sums on the original denominator band, at every integer cutoff X", 22, muted)
panels = [(["A", "B"], "The two scales", 183, 421, -2850, 850, [-2500, -2000, -1500, -1000, -500, 0, 500]),
          (["V"], "The difference", 543, 774, -3000, 370, [-2500, -2000, -1500, -1000, -500, 0])]
for keys, title, top, bottom, ymin, ymax, ticks in panels:
    ypos = lambda v: bottom-(bottom-top)*(v-ymin)/(ymax-ymin)
    label(46, top-44, title, 24, bold=True)
    labels = [("A", "A₅(X)"), ("B", "A₅(X/5)")] if len(keys) == 2 else [("V", "V(X) = A₅(X) − A₅(X/5)")]
    for i, (key, title) in enumerate(labels):
        left = 318+185*i
        line([(left, top-43), (left+28, top-43)], col[key], 3)
        label(left+36, top-43, title, 19, col[key])
    for v in ticks:
        y = ypos(v)
        line([(L, y), (R, y)], "#7F9385" if v == 0 else grid)
        label(L-12, y, number(v), 16, muted, "rm")
    for x in (start, peak, end):
        for y in range(top, bottom-1, 9):
            line([(xpos(x), y), (xpos(x), min(y+4,bottom))], "#85968A")
    for key in keys:
        for row in rows:
            draw.rectangle([round(xpos(row["lo"])*S), round(ypos(row["max"+key])*S),
                            round(xpos(row["hi"])*S), round(ypos(row["min"+key])*S)], fill=widths[key])
        line([(xpos(r["lo"]), ypos(r[key])) for r in rows]+[(xpos(end), ypos(values[end][key]))],
             col[key], 1.2)
        for x in (start, peak, end):
            marker(xpos(x), ypos(values[x][key]), col[key])
        px, py = xpos(peak), ypos(values[peak][key])
        # Use a small opaque backing so exact labels stay legible over the envelope.
        yoff = 20 if key in ("A", "V") else -20
        msg = ("+" if values[peak][key] > 0 else "")+number(values[peak][key])
        tx, ty = round((px+12)*S), round((py+yoff)*S)
        face = typ(18, True)
        box = draw.textbbox((tx, ty), msg, font=face, anchor="lm")
        draw.rectangle((box[0]-4*S, box[1]-3*S, box[2]+4*S, box[3]+3*S), fill=bg)
        draw.text((tx, ty), msg, font=face, fill=col[key], anchor="lm")
    if keys == ["V"]:
        for x,msg,align in [(start,"Opening zero","lm"),(peak,"First deepest cutoff","mm"),(end,"Closing zero","rm")]:
            label(xpos(x),bottom+25,number(x),20,fg,align,True)
            label(xpos(x),bottom+54,msg,16,muted,align)

line([(44,855),(W-44,855)],grid)
label(45,885,"Lines join bin-opening samples and the closing value. Shading spans each bin’s exact minimum and maximum.",19,muted)
im.resize((W,H),Image.Resampling.LANCZOS).save(folder/"five_switch.png")
