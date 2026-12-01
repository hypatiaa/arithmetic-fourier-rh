from pathlib import Path
from math import sqrt
from PIL import Image, ImageDraw, ImageFont

root = Path(__file__).resolve().parent
fonts = Path("C:/Windows/Fonts")
paper, ink, muted = "#FAF8F1", "#172E37", "#435C64"
teal, gold, quiet = "#00695F", "#854100", "#AABAB7"
image = Image.new("RGB", (820, 1655), paper)
draw = ImageDraw.Draw(image)

def label(x, y, value, size, color=ink, face="segoeui", anchor="lm"):
    font = ImageFont.truetype(str(fonts / (face + ".ttf")), size)
    draw.text((x, y), value, font=font, fill=color, anchor=anchor)

def edge(p, q, color, arrow=False):
    x, y = p
    dx, dy = q[0]-x, q[1]-y
    length = sqrt(dx*dx + dy*dy)
    ux, uy = dx/length, dy/length
    tip = (q[0]-ux*81, q[1]-uy*81)
    draw.line([p, q], fill=color, width=5 if arrow else 3)
    if arrow:
        bx, by = tip[0]-ux*17, tip[1]-uy*17
        draw.polygon([tip, (bx-uy*8, by+ux*8), (bx+uy*8, by-ux*8)], fill=color)

def panel(y, title, weights):
    draw.rounded_rectangle((24, y, 796, y+454), radius=24, fill="#FFFFFF", outline="#CDD8D2", width=2)
    label(50, y+40, title, 32, face="georgiab")
    low, left, right, high = (410,y+337), (155,y+230), (665,y+230), (410,y+123)
    edge(low, left, quiet)
    edge(right, high, quiet)
    edge(low, right, teal, True)
    edge(left, high, gold, True)
    def delta(p, q, n, color):
        cx, cy = (p[0]+q[0])//2, (p[1]+q[1])//2
        label(cx-12,cy-23,format(n,"+,").replace("-","−"),24,color,"segoeuib","mm")
    d0, d1 = weights[2]-weights[0], weights[3]-weights[1]
    delta(low,right,d0,teal)
    delta(left,high,d1,gold)
    for pos, node, value in zip([low,left,right,high],["r","3r","5r","15r"],weights):
        x,y0=pos
        draw.rounded_rectangle((x-72,y0-26,x+72,y0+26),radius=15,fill="#EFF3EF",outline=quiet,width=2)
        label(x,y0,f"{node}  ·  {value:,}",22,ink,"segoeuib","mm")
    def num(n):
        return f"{n:,}".replace("-","−")
    first = num(d1) if d1>=0 else "("+num(d1)+")"
    second = num(d0) if d0>=0 else "("+num(d0)+")"
    label(410,y+408,f"{first}  −  {second}  =  {num(d1-d0)}",34,ink,"segoeuib","mm")

label(36,48,"Taking a difference twice",46,face="georgiab")
label(38,110,"Each dot pairs a divisor with its weight. Both arrows add factor 5.",24)
label(38,148,"Teal starts at r. Ochre starts at 3r. Subtract teal from ochre.",24,muted)
panel(193,"Equal changes cancel", [2,5,9,12])
panel(667,"A larger change leaves a surplus", [2,5,9,14])
lo, hi, B, a, r = 6494029, 6496576, 2548, 631, 2059
def hits(b):
    return max(0, hi-max(lo,a*b)+1) if b>B else 0
weights = [hits(d*r) for d in (1,3,5,15)]
assert weights == [0,2548,432,0]
panel(1141,"Clipping in the actual RH window", weights)
label(40,1626,"Actual row: a = 631, j = 1, r = 2,059. Weights count cutoffs.",23,muted)
image.save(root / "FCA_DIAMOND_DIFFERENCE_20261201.png", optimize=True)
