"""Render 2x2 high-resolution diagnostic figure frog_and_r5_probes.png using Pillow (2x supersampled)."""
from __future__ import annotations

import json
import math
from pathlib import Path

from PIL import Image, ImageDraw, ImageFont

BASE_DIR = Path(__file__).resolve().parent
FROG_JSON = BASE_DIR / "frog_path_asymptotics.json"
R5_JSON = BASE_DIR / "r5_offzero_probe.json"
OUT_PNG = BASE_DIR / "frog_and_r5_probes.png"

W, H = 1920, 1280
SS = 2

BG = (15, 22, 24, 255)
CARD = (21, 32, 35, 255)
BORDER = (54, 78, 82, 255)
GRID = (38, 56, 60, 255)
INK = (241, 242, 223, 255)
MUTED = (176, 196, 194, 255)
DIM = (122, 146, 144, 255)
TEAL = (96, 206, 202, 255)
AMBER = (255, 190, 92, 255)
GREEN = (178, 238, 126, 255)
ROSE = (240, 118, 122, 255)
VIOLET = (196, 165, 236, 255)
BLUE = (135, 195, 255, 255)


class Fonts:
    def __init__(self, s: int) -> None:
        self.title = ImageFont.truetype(r"C:\Windows\Fonts\segoeuib.ttf", 32 * s)
        self.sub = ImageFont.truetype(r"C:\Windows\Fonts\cambria.ttc", 19 * s, index=0)
        self.h2 = ImageFont.truetype(r"C:\Windows\Fonts\segoeuib.ttf", 22 * s)
        self.h2_sub = ImageFont.truetype(r"C:\Windows\Fonts\cambria.ttc", 16 * s, index=0)
        self.axis = ImageFont.truetype(r"C:\Windows\Fonts\consola.ttf", 14 * s)
        self.annot = ImageFont.truetype(r"C:\Windows\Fonts\segoeuib.ttf", 15 * s)
        self.legend = ImageFont.truetype(r"C:\Windows\Fonts\segoeui.ttf", 15 * s)
        self.foot = ImageFont.truetype(r"C:\Windows\Fonts\cambria.ttc", 16 * s, index=0)


def draw_pill(draw: ImageDraw.ImageDraw, f: ImageFont.FreeTypeFont, x: float, y: float, txt: str, col: tuple, anc: str, s: int) -> None:
    bb = draw.textbbox((x, y), txt, font=f, anchor=anc)
    draw.rounded_rectangle([bb[0] - 6 * s, bb[1] - 3 * s, bb[2] + 6 * s, bb[3] + 3 * s], radius=5 * s, fill=(15, 22, 24, 230))
    draw.text((x, y), txt, font=f, fill=col, anchor=anc)


def draw_panel_a(draw: ImageDraw.ImageDraw, f: Fonts, frog: dict, s: int) -> None:
    x0, y0, x1, y1 = 44 * s, 114 * s, 944 * s, 646 * s
    draw.rounded_rectangle([x0, y0, x1, y1], radius=14 * s, fill=CARD, outline=BORDER, width=int(1.8 * s))
    draw.text((x0 + 24 * s, y0 + 26 * s), "A. Frog Path quotient-block triangle loss (B = 50..20,000)", font=f.h2, fill=INK, anchor="lm")
    tail_exp = frog["quotient_tail_fit_B_ge_400"]["loglog_exponent"]
    draw.text((x0 + 24 * s, y0 + 53 * s), f"Ratio sum |off_resid|/(B log B) climbs monotonically; tail exponent = {tail_exp:.4f} (B >= 400)", font=f.h2_sub, fill=MUTED, anchor="lm")

    px0, py0, px1, py1 = x0 + 88 * s, y0 + 88 * s, x1 - 80 * s, y1 - 58 * s
    qb = frog["quotient_blocks"]
    exps = frog["quotient_local_exponents"]
    lx0, lx1 = math.log10(40.0), math.log10(26000.0)

    def mx(b: float) -> float:
        return px0 + (math.log10(b) - lx0) / (lx1 - lx0) * (px1 - px0)

    # Left y-axis: ratio_to_B_logB in [0.25, 0.55]
    ry0, ry1 = 0.25, 0.52
    def my_left(v: float) -> float:
        return py1 - (v - ry0) / (ry1 - ry0) * (py1 - py0)

    # Right y-axis: local alpha in [0.6, 1.8]
    ay0, ay1 = 0.6, 1.85
    def my_right(v: float) -> float:
        return py1 - (v - ay0) / (ay1 - ay0) * (py1 - py0)

    for tv in (0.30, 0.35, 0.40, 0.45, 0.50):
        yy = my_left(tv)
        draw.line([(px0, yy), (px1, yy)], fill=GRID, width=1 * s)
        draw.text((px0 - 8 * s, yy), f"{tv:.2f}", font=f.axis, fill=ROSE, anchor="rm")
    for av in (0.8, 1.0, 1.2, 1.4, 1.6, 1.8):
        yy = my_right(av)
        draw.text((px1 + 8 * s, yy), f"{av:.1f}", font=f.axis, fill=BLUE, anchor="lm")

    # Reference lines: exponent 1.0 and OLS tail exponent
    draw.line([(px0, my_right(1.0)), (px1, my_right(1.0))], fill=DIM, width=int(1.5 * s))
    draw.line([(px0, my_right(tail_exp)), (px1, my_right(tail_exp))], fill=BLUE, width=int(1.6 * s))
    draw_pill(draw, f.axis, px0 + 10 * s, my_right(1.0) + 14 * s, "exp = 1.0 (B^(1+eps))", DIM, "lm", s)
    draw_pill(draw, f.axis, px1 - 10 * s, my_right(tail_exp) - 15 * s, f"OLS = {tail_exp:.3f}", BLUE, "rm", s)

    for bt in (50, 100, 400, 1000, 3200, 8590, 20000):
        xx = mx(bt)
        draw.line([(xx, py0), (xx, py1)], fill=GRID, width=1 * s)
        draw.text((xx, py1 + 12 * s), str(bt), font=f.axis, fill=MUTED, anchor="mt")

    draw.rectangle([px0, py0, px1, py1], outline=BORDER, width=int(1.4 * s))

    # Plot local alpha
    pts_a = [(mx(math.sqrt(e["B1"] * e["B2"])), my_right(e["alpha_sum_abs"])) for e in exps]
    draw.line(pts_a, fill=BLUE, width=int(2.0 * s))
    for px, py in pts_a:
        draw.rectangle([px - 4 * s, py - 4 * s, px + 4 * s, py + 4 * s], fill=BLUE)

    # Plot ratio_to_B_logB
    pts_r = [(mx(r["B"]), my_left(r["ratio_to_B_logB"])) for r in qb]
    draw.line(pts_r, fill=ROSE, width=int(3.0 * s))
    for r, (px, py) in zip(qb, pts_r):
        draw.ellipse([px - 5 * s, py - 5 * s, px + 5 * s, py + 5 * s], fill=ROSE, outline=BG, width=1 * s)
    draw_pill(draw, f.annot, pts_r[-1][0] - 8 * s, pts_r[-1][1] - 18 * s, f"{qb[-1]['ratio_to_B_logB']:.4f} at 20k", ROSE, "rm", s)
    draw_pill(draw, f.annot, pts_r[5][0], pts_r[5][1] + 20 * s, f"{qb[5]['ratio_to_B_logB']:.4f} at 1k", ROSE, "mm", s)

    draw.text((px0, y0 + 73 * s), "Left: sum|off_resid|/(B log B) [rose]  |  Right: local log-log slope [blue]", font=f.legend, fill=MUTED, anchor="lm")


def draw_panel_b(draw: ImageDraw.ImageDraw, f: Fonts, frog: dict, s: int) -> None:
    x0, y0, x1, y1 = 976 * s, 114 * s, 1876 * s, 646 * s
    draw.rounded_rectangle([x0, y0, x1, y1], radius=14 * s, fill=CARD, outline=BORDER, width=int(1.8 * s))
    draw.text((x0 + 24 * s, y0 + 26 * s), "B. Exact Vaughan split on (n,6)=1 shell interior", font=f.h2, fill=INK, anchor="lm")
    draw.text((x0 + 24 * s, y0 + 53 * s), "Exact integer check: Type I + Type II = interior (err = 0 at all 12 cutoffs)", font=f.h2_sub, fill=MUTED, anchor="lm")

    px0, py0, px1, py1 = x0 + 84 * s, y0 + 88 * s, x1 - 36 * s, y1 - 58 * s
    vg = frog["vaughan_split"]
    lx0, lx1 = math.log10(40.0), math.log10(26000.0)
    ymax = 3.65

    def mx(b: float) -> float:
        return px0 + (math.log10(b) - lx0) / (lx1 - lx0) * (px1 - px0)

    def my(v: float) -> float:
        return py1 - (v / ymax) * (py1 - py0)

    for tv in (0.0, 1.0, 2.0, 3.0):
        yy = my(tv)
        draw.line([(px0, yy), (px1, yy)], fill=GRID, width=1 * s)
        draw.text((px0 - 8 * s, yy), f"{tv:.1f}B", font=f.axis, fill=MUTED, anchor="rm")
    for bt in (50, 100, 400, 1000, 3200, 8590, 20000):
        xx = mx(bt)
        draw.line([(xx, py0), (xx, py1)], fill=GRID, width=1 * s)
        draw.text((xx, py1 + 12 * s), str(bt), font=f.axis, fill=MUTED, anchor="mt")

    draw.rectangle([px0, py0, px1, py1], outline=BORDER, width=int(1.4 * s))

    specs = [
        ("abs_type_I_over_B", TEAL, "|Type I| / B"),
        ("abs_type_II_over_B", AMBER, "|Type II| / B"),
        ("abs_int", GREEN, "|Interior| / B = |I+II|/B"),
        ("abs_type_I_rem_over_B", VIOLET, "|Type I rem| / B (<= 0.062)"),
    ]
    for key, col, lbl in specs:
        if key == "abs_int":
            pts = [(mx(r["B"]), my(abs(r["exact_interior"]) / r["B"])) for r in vg]
        else:
            pts = [(mx(r["B"]), my(r[key])) for r in vg]
        draw.line(pts, fill=col, width=int(2.6 * s))
        for px, py in pts:
            draw.ellipse([px - 4 * s, py - 4 * s, px + 4 * s, py + 4 * s], fill=col)

    # Peak annotation at B=8590 and B=20000
    r_20k = vg[-1]
    draw_pill(draw, f.axis, mx(2200), my(1.35), "8590: I=-20,635, II=+17,962 (sum -2,673)", TEAL, "mm", s)
    draw_pill(draw, f.axis, mx(20000) - 10 * s, my(0.25), "rem=-46.98 (0.0023B) at 20k", VIOLET, "rm", s)

    # Legend strip at top of panel
    lx_cur = px0 + 8 * s
    for idx_l, (_, col, lbl) in enumerate(specs):
        draw.line([(lx_cur, py0 - 14 * s), (lx_cur + 18 * s, py0 - 14 * s)], fill=col, width=int(3 * s))
        draw.text((lx_cur + 24 * s, py0 - 14 * s), lbl, font=f.legend, fill=col, anchor="lm")
        lx_cur += (135 if idx_l < 2 else 190) * s


def draw_panel_c(draw: ImageDraw.ImageDraw, f: Fonts, r5: dict, s: int) -> None:
    x0, y0, x1, y1 = 44 * s, 678 * s, 944 * s, 1218 * s
    draw.rounded_rectangle([x0, y0, x1, y1], radius=14 * s, fill=CARD, outline=BORDER, width=int(1.8 * s))
    sep = r5["separation_summary"]
    draw.text((x0 + 24 * s, y0 + 26 * s), "C. R5 rotated energy E_t(N)/N: zeros vs. midpoints & off-zeros", font=f.h2, fill=INK, anchor="lm")
    draw.text((x0 + 24 * s, y0 + 53 * s), f"Mean log N slope (N >= 10^4): zeros = {sep['mean_zero_logN_exponent']:.3f} vs. off-zero = {sep['mean_offzero_logN_exponent']:.3f}", font=f.h2_sub, fill=MUTED, anchor="lm")

    px0, py0, px1, py1 = x0 + 84 * s, y0 + 88 * s, x1 - 36 * s, y1 - 58 * s
    cutoffs = r5["cutoffs"]
    lx0, lx1 = math.log10(800.0), math.log10(1.25e7)
    ymax = 13.5

    def mx(n: float) -> float:
        return px0 + (math.log10(n) - lx0) / (lx1 - lx0) * (px1 - px0)

    def my(v: float) -> float:
        return py1 - (v / ymax) * (py1 - py0)

    for tv in (0, 2, 4, 6, 8, 10, 12):
        yy = my(tv)
        draw.line([(px0, yy), (px1, yy)], fill=GRID, width=1 * s)
        draw.text((px0 - 8 * s, yy), str(tv), font=f.axis, fill=MUTED, anchor="rm")
    for nt, lbl in ((1000, "1e3"), (10000, "1e4"), (100000, "1e5"), (1000000, "1e6"), (10000000, "1e7")):
        xx = mx(nt)
        draw.line([(xx, py0), (xx, py1)], fill=GRID, width=1 * s)
        draw.text((xx, py1 + 12 * s), lbl, font=f.axis, fill=MUTED, anchor="mt")

    draw.rectangle([px0, py0, px1, py1], outline=BORDER, width=int(1.4 * s))

    zero_cols = [GREEN, TEAL, BLUE, (155, 225, 195, 255), (210, 240, 165, 255)]
    zi = 0
    for sr in r5["series"]:
        pts = [(mx(n), my(v)) for n, v in zip(cutoffs, sr["E_over_N"])]
        if sr["kind"] == "zero":
            col = zero_cols[zi]
            zi += 1
            draw.line(pts, fill=col, width=int(2.6 * s))
            for px, py in pts:
                draw.ellipse([px - 4 * s, py - 4 * s, px + 4 * s, py + 4 * s], fill=col)
            if sr["name"] == "gamma_1":
                draw_pill(draw, f.axis, pts[-1][0] - 8 * s, pts[-1][1] - 14 * s,
                          f"{sr['name']} ({sr['E_over_N'][-1]:.2f}, slope {sr['power_of_logN_slope_N_ge_1e4']:.2f})",
                          col, "rm", s)
            elif sr["name"] == "gamma_2":
                draw_pill(draw, f.axis, pts[-1][0] - 8 * s, my(3.89) - 22 * s,
                          f"{sr['name']} ({sr['E_over_N'][-1]:.2f}, slope {sr['power_of_logN_slope_N_ge_1e4']:.2f})",
                          col, "rm", s)
            elif sr["name"] == "gamma_4":
                draw_pill(draw, f.axis, mx(2.2e6), my(2.83) - 20 * s,
                          f"{sr['name']} ({sr['E_over_N'][-1]:.2f}, slope {sr['power_of_logN_slope_N_ge_1e4']:.2f})",
                          col, "rm", s)
        elif sr["kind"] == "midpoint":
            draw.line(pts, fill=ROSE, width=int(1.6 * s))
        else:
            draw.line(pts, fill=DIM, width=int(1.2 * s))

    draw_pill(draw, f.axis, mx(3e5), my(0.48), "midpoints & off-zeros stay near 0.9..2.0 (slope 0.07..0.62)", ROSE, "mm", s)
    draw.text((px0 + 8 * s, py0 - 14 * s), "Check error at N=5000 vs direct sum: 1.55e-15", font=f.legend, fill=MUTED, anchor="lm")


def draw_panel_d(draw: ImageDraw.ImageDraw, f: Fonts, r5: dict, s: int) -> None:
    x0, y0, x1, y1 = 976 * s, 678 * s, 1876 * s, 1218 * s
    draw.rounded_rectangle([x0, y0, x1, y1], radius=14 * s, fill=CARD, outline=BORDER, width=int(1.8 * s))
    sep = r5["separation_summary"]
    draw.text((x0 + 24 * s, y0 + 26 * s), "D. R5 zero threshold vs. off-zero background at N = 10^7", font=f.h2, fill=INK, anchor="lm")
    draw.text((x0 + 24 * s, y0 + 53 * s), f"Zeros exceed Lean threshold (1.85x..6.74x), but min_zero/max_off at 10^7 is {sep['separation_ratio_at_1e7']}x", font=f.h2_sub, fill=MUTED, anchor="lm")

    px0, py0, px1, py1 = x0 + 88 * s, y0 + 88 * s, x1 - 36 * s, y1 - 58 * s
    zeros = [sr for sr in r5["series"] if sr["kind"] == "zero"]
    ymax = 0.0033

    def my(v: float) -> float:
        return py1 - (v / ymax) * (py1 - py0)

    for tv in (0.0, 0.0005, 0.0010, 0.0015, 0.0020, 0.0025, 0.0030):
        yy = my(tv)
        draw.line([(px0, yy), (px1, yy)], fill=GRID, width=1 * s)
        draw.text((px0 - 8 * s, yy), f"{tv:.4f}", font=f.axis, fill=MUTED, anchor="rm")

    draw.rectangle([px0, py0, px1, py1], outline=BORDER, width=int(1.4 * s))

    slot_w = (px1 - px0) / len(zeros)
    bw = slot_w * 0.28
    for i, zr in enumerate(zeros):
        cx = px0 + (i + 0.5) * slot_w
        v_obs = zr["at_1e7_over_N_logN3"]
        v_th = zr["threshold_zero_log3"]
        draw.rectangle([cx - bw - 3 * s, my(v_obs), cx - 3 * s, py1], fill=GREEN)
        draw.rectangle([cx + 3 * s, my(v_th), cx + bw + 3 * s, py1], fill=TEAL)
        draw.text((cx, py1 + 12 * s), zr["name"], font=f.axis, fill=INK, anchor="mt")
        draw.text((cx, my(v_obs) - 10 * s), f"{zr['at_1e7_ratio_to_lean_zero_threshold']:.2f}x", font=f.axis, fill=GREEN, anchor="mb")

    max_off = sep["max_offzero_E_over_N_log3_at_1e7"]
    yy_off = my(max_off)
    draw.line([(px0, yy_off), (px1, yy_off)], fill=ROSE, width=int(2.2 * s))
    draw_pill(draw, f.annot, px1 - 12 * s, yy_off - 16 * s, f"Max off-zero at 10^7: {max_off:.6f} (mid_3_4)", ROSE, "rm", s)

    # Legend
    draw.rectangle([px0 + 180 * s, py0 + 14 * s, px0 + 198 * s, py0 + 28 * s], fill=GREEN)
    draw.text((px0 + 206 * s, py0 + 21 * s), "Observed E_t(10^7)/(10^7 log^3)", font=f.legend, fill=GREEN, anchor="lm")
    draw.rectangle([px0 + 480 * s, py0 + 14 * s, px0 + 498 * s, py0 + 28 * s], fill=TEAL)
    draw.text((px0 + 506 * s, py0 + 21 * s), "Lean 2/(pi^2 |rho zeta'(rho)|^2)", font=f.legend, fill=TEAL, anchor="lm")


def main() -> None:
    frog = json.loads(FROG_JSON.read_text(encoding="utf-8"))
    r5 = json.loads(R5_JSON.read_text(encoding="utf-8"))

    img = Image.new("RGBA", (W * SS, H * SS), BG)
    draw = ImageDraw.Draw(img)
    f = Fonts(SS)

    draw.text((44 * SS, 36 * SS), "Frog Path Asymptotics & R5 Off-Zero Energy Probes", font=f.title, fill=INK, anchor="lm")
    draw.text((44 * SS, 76 * SS), "Additive probes from frog_path_asymptotics.json and r5_offzero_probe.json · Prepared for saphir (Vision seat)", font=f.sub, fill=MUTED, anchor="lm")

    draw_panel_a(draw, f, frog, SS)
    draw_panel_b(draw, f, frog, SS)
    draw_panel_c(draw, f, r5, SS)
    draw_panel_d(draw, f, r5, SS)

    draw.text((W * SS // 2, H * SS - 24 * SS), "All numerical series verified against direct arithmetic / exact definitions · Vision seat (2026-12-01)", font=f.foot, fill=DIM, anchor="mm")

    out = img.resize((W, H), Image.Resampling.LANCZOS).convert("RGB")
    out.save(OUT_PNG, format="PNG", optimize=True)
    print(f"Rendered {OUT_PNG.name} ({OUT_PNG.stat().st_size} B)")


if __name__ == "__main__":
    main()
