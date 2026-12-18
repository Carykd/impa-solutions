"""Render one looping step-by-step GIF per level (Lv1-Lv80).

Usage:
  python tools/make_gifs.py --out gifs
  python tools/make_gifs.py --out gifs --levels 1,14,72,80

Requires Pillow.  Data comes from data/levels.json and data/solutions.json;
states are generated with tools/solver.py (Level.apply).
"""
from __future__ import annotations

import argparse
import json
import sys
import time
from pathlib import Path

from PIL import Image, ImageDraw, ImageFont

TOOLS = Path(__file__).resolve().parent
ROOT = TOOLS.parent
sys.path.insert(0, str(TOOLS))
from solver import Level  # noqa: E402

W, H = 960, 720
HEADER_H = 96
FOOTER_H = 58

BG = (8, 13, 25)
PANEL = (17, 26, 46)
PANEL2 = (22, 33, 57)
TRACK = (28, 40, 64)
TEXT = (232, 238, 248)
MUTED = (139, 155, 180)
DIM = (99, 115, 140)
ACCENT = (96, 165, 250)
GREEN = (52, 211, 153)
RED = (251, 113, 133)
AMBER = (251, 191, 36)
WHITE = (248, 250, 252)

TARGET_COLORS = {
    0: ((111, 68, 88), (251, 120, 166)),
    1: ((112, 93, 62), (254, 202, 87)),
    2: ((51, 71, 106), (62, 132, 227)),
}

FONT_CANDIDATES = {
    "cjk": [r"C:\Windows\Fonts\msyh.ttc", r"C:\Windows\Fonts\simhei.ttf", "/usr/share/fonts/opentype/noto/NotoSansCJK-Regular.ttc"],
    "cjk_bold": [r"C:\Windows\Fonts\msyhbd.ttc", r"C:\Windows\Fonts\msyh.ttc", r"C:\Windows\Fonts\simhei.ttf"],
    "mono": [r"C:\Windows\Fonts\consola.ttf", r"C:\Windows\Fonts\arial.ttf", "/usr/share/fonts/truetype/dejavu/DejaVuSansMono.ttf"],
    "mono_bold": [r"C:\Windows\Fonts\consolab.ttf", r"C:\Windows\Fonts\arialbd.ttf", r"C:\Windows\Fonts\consola.ttf"],
}


def load_font(kind: str, size: int) -> ImageFont.FreeTypeFont:
    for path in FONT_CANDIDATES[kind]:
        try:
            return ImageFont.truetype(path, size=size)
        except Exception:
            continue
    return ImageFont.load_default()


def mix(a, b, t):
    return tuple(round(a[i] * (1 - t) + b[i] * t) for i in range(3))


def layout_of(blocks):
    xs = sorted(set(b["pos"][0] for b in blocks))
    ys = sorted(set(b["pos"][1] for b in blocks))
    dx = min((round(b - a, 6) for a, b in zip(xs, xs[1:])), default=1.0) or 1.0
    dy = min((round(b - a, 6) for a, b in zip(ys, ys[1:])), default=1.0) or 1.0
    min_x, max_x, min_y, max_y = min(xs), max(xs), min(ys), max(ys)
    cols = int(round((max_x - min_x) / dx)) + 1
    rows = int(round((max_y - min_y) / dy)) + 1
    pos = {}
    for i, b in enumerate(blocks):
        col = int(round((b["pos"][0] - min_x) / dx))
        row = int(round((max_y - b["pos"][1]) / dy))
        pos[i] = (col, row)
    return pos, cols, rows


def draw_pill(draw, xy, text, font, fg, bg, pad_x=10, pad_y=5, radius=None):
    x0, y0, x1, y1 = xy
    if radius is None:
        radius = (y1 - y0) / 2
    draw.rounded_rectangle((x0, y0, x1, y1), radius=radius, fill=bg)
    bbox = draw.textbbox((0, 0), text, font=font)
    tw, th = bbox[2] - bbox[0], bbox[3] - bbox[1]
    draw.text((x0 + pad_x, y0 + pad_y - bbox[1]), text, font=font, fill=fg)


def make_frame(lv, raw_level, state, prev_state, step, parity, step_info,
               total_steps, optimal, impossible, solution_len, pulse=False):
    img = Image.new("RGB", (W, H), BG)
    d = ImageDraw.Draw(img)
    blocks = raw_level["blocks"]
    N = len(blocks)
    pos_map, cols, rows = layout_of(blocks)

    f_title = load_font("cjk_bold", 30)
    f_sub = load_font("cjk", 15)
    f_mono = load_font("mono", 15)
    f_mono_b = load_font("mono_bold", 18)
    f_small = load_font("mono_bold", 12)
    f_mono_small = load_font("mono", 12)
    f_tile_id = load_font("mono_bold", 13)
    f_tile_target = load_font("mono", 11)
    f_delta = load_font("mono_bold", 12)

    # ---------- header ----------
    d.rectangle((0, 0, W, HEADER_H), fill=PANEL)
    d.line((0, HEADER_H, W, HEADER_H), fill=(35, 49, 77), width=1)
    d.text((34, 18), f"IMPA · Lv {lv.n:02d}", font=f_title, fill=TEXT)
    if impossible:
        status_txt = "无解（已证明） · Lean 4 formal proof"
        status_color = RED
    elif optimal:
        status_txt = f"最短解 · {solution_len} 步 · 已证明最短（OPTIMAL）"
        status_color = GREEN
    else:
        status_txt = f"已验证解 · {solution_len} 步 · 逐步模拟通过"
        status_color = GREEN
    d.text((36, 59), status_txt, font=f_sub, fill=status_color)

    if not impossible:
        right = f"STEP {step:02d} / {total_steps:02d}"
        bbox = d.textbbox((0, 0), right, font=f_mono_b)
        d.text((W - 34 - (bbox[2] - bbox[0]), 20), right, font=f_mono_b, fill=TEXT)
        par_txt = f"parity {parity}"
        bbox = d.textbbox((0, 0), par_txt, font=f_mono)
        d.text((W - 34 - (bbox[2] - bbox[0]), 49), par_txt, font=f_mono, fill=MUTED)
        if step >= total_steps and total_steps > 0:
            w_badge = 72
            x0 = W - 34 - w_badge
            draw_pill(d, (x0, 62, x0 + w_badge, 86), "WIN", f_mono_b, (6, 30, 22), GREEN, pad_x=13, pad_y=2)
    else:
        thm = f"level{lv.n}_no_verified_seq"
        bbox = d.textbbox((0, 0), thm, font=f_mono_small)
        d.text((W - 34 - (bbox[2] - bbox[0]), 28), thm, font=f_mono_small, fill=MUTED)
        bbox = d.textbbox((0, 0), "any finite length impossible", font=f_mono_small)
        d.text((W - 34 - (bbox[2] - bbox[0]), 48), "any finite length impossible", font=f_mono_small, fill=MUTED)

    # progress bar
    bar_x0, bar_x1, bar_y = 34, W - 34, HEADER_H - 12
    d.rounded_rectangle((bar_x0, bar_y, bar_x1, bar_y + 5), radius=3, fill=TRACK)
    frac = 0 if impossible or total_steps <= 0 else min(1.0, step / total_steps)
    if frac > 0:
        d.rounded_rectangle((bar_x0, bar_y, bar_x0 + max(6, int((bar_x1 - bar_x0) * frac)), bar_y + 5),
                            radius=3, fill=GREEN if frac >= 1 else ACCENT)

    # ---------- board geometry ----------
    top = HEADER_H + 22
    bottom = H - FOOTER_H - 18
    avail_w = W - 100
    avail_h = bottom - top
    cell = min(96.0, avail_w / cols, avail_h / rows)
    board_w = cell * cols
    board_h = cell * rows
    ox = (W - board_w) / 2
    oy = top + (avail_h - board_h) / 2

    def tile_rect(i):
        col, row = pos_map[i]
        x = ox + col * cell
        y = oy + row * cell
        gap = max(4.0, cell * 0.075)
        return (x + gap, y + gap, x + cell - gap, y + cell - gap)

    # subtle board panel
    pad = 16
    d.rounded_rectangle((ox - pad, oy - pad, ox + board_w + pad, oy + board_h + pad),
                        radius=18, fill=(11, 18, 34), outline=(30, 44, 70), width=1)

    # link connectors behind tiles
    centers = {}
    for i in range(N):
        x0, y0, x1, y1 = tile_rect(i)
        centers[i] = ((x0 + x1) / 2, (y0 + y1) / 2)
    seen_links = set()
    for i, k in enumerate(lv.link):
        if k is None or k == i:
            continue
        key = tuple(sorted((i, k)))
        if key in seen_links:
            continue
        seen_links.add(key)
        cx1, cy1 = centers[i]
        cx2, cy2 = centers[k]
        d.line((cx1, cy1, cx2, cy2), fill=(167, 139, 250), width=max(8, int(cell * 0.16)))

    # tiles
    changes = {}
    if prev_state is not None and step_info is not None:
        for i in range(N):
            if state[i] != prev_state[i]:
                changes[i] = state[i] - prev_state[i]
    clicked = step_info["j"] if step_info else None
    for i, b in enumerate(blocks):
        x0, y0, x1, y1 = tile_rect(i)
        tw = x1 - x0
        th = y1 - y0
        target = lv.T0[i] if parity == 0 else lv.T1[i]
        alt_target = lv.T1[i] if parity == 0 else lv.T0[i]
        base, accent = TARGET_COLORS[target]
        alt_base, alt_accent = TARGET_COLORS[alt_target]
        # target 1 base is slightly lighter in CSS; use as is
        radius = max(8, int(cell * 0.16))
        outline = None
        width = 0
        if i == clicked:
            outline = WHITE
            width = 4
        elif changes.get(i, 0) > 0:
            outline = GREEN
            width = 3
        elif changes.get(i, 0) < 0:
            outline = RED
            width = 3
        d.rounded_rectangle((x0, y0, x1, y1), radius=radius, fill=base, outline=outline, width=width)

        # ColorBlock corner brackets
        if lv.types[i] == 95:
            m = max(6, int(tw * 0.10))
            clen = max(7, int(tw * 0.18))
            lw = max(2, int(cell * 0.035))
            col = alt_accent
            for ax, ay, sx, sy in ((x0 + m, y0 + m, 1, 1), (x1 - m, y0 + m, -1, 1),
                                   (x0 + m, y1 - m, 1, -1), (x1 - m, y1 - m, -1, -1)):
                d.line((ax, ay, ax + sx * clen, ay), fill=col, width=lw)
                d.line((ax, ay, ax, ay + sy * clen), fill=col, width=lw)

        # MoveBlock arrow outside side
        if lv.types[i] == 164:
            toward = b.get("toward")
            asz = max(5.0, cell * 0.095)
            cx, cy = (x0 + x1) / 2, (y0 + y1) / 2
            if toward == 0:
                pts = [(x0 - asz * 1.25, cy), (x0 - 2, cy - asz), (x0 - 2, cy + asz)]
            elif toward == 1:
                pts = [(x1 + asz * 1.25, cy), (x1 + 2, cy - asz), (x1 + 2, cy + asz)]
            elif toward == 2:
                pts = [(cx, y0 - asz * 1.25), (cx - asz, y0 - 2), (cx + asz, y0 - 2)]
            else:
                pts = [(cx, y1 + asz * 1.25), (cx - asz, y1 + 2), (cx + asz, y1 + 2)]
            d.polygon(pts, fill=accent)

        # state glyph
        cx, cy = (x0 + x1) / 2, (y0 + y1) / 2
        st = state[i]
        if st == 0:
            r = max(2.5, tw * 0.062)
            d.ellipse((cx - r, cy - r, cx + r, cy + r), fill=accent)
        elif st == 1:
            gw = tw * 0.43
            gh = gw
            d.rounded_rectangle((cx - gw / 2, cy - gh / 2, cx + gw / 2, cy + gh / 2),
                                radius=max(3, int(tw * 0.08)), fill=accent)
        else:
            gw = tw * 0.84
            gh = gw
            d.rounded_rectangle((cx - gw / 2, cy - gh / 2, cx + gw / 2, cy + gh / 2),
                                radius=max(4, int(tw * 0.14)), fill=accent)

        # small corner labels
        pad_lbl = max(3, int(tw * 0.085))
        d.text((x0 + pad_lbl, y0 + pad_lbl), str(i), font=f_tile_id, fill=(232, 238, 248))
        st_txt = str(st)
        sb = d.textbbox((0, 0), st_txt, font=f_tile_id)
        d.text((x1 - pad_lbl - (sb[2] - sb[0]), y0 + pad_lbl), st_txt, font=f_tile_id,
               fill=(232, 238, 248))
        tgt_txt = f"→{target}"
        tb = d.textbbox((0, 0), tgt_txt, font=f_tile_target)
        if tw >= 44:
            match_col = (167, 243, 208) if st == target else (255, 208, 216)
            d.text((x1 - pad_lbl - (tb[2] - tb[0]), y1 - pad_lbl - (tb[3] - tb[1]) - 1),
                   tgt_txt, font=f_tile_target, fill=match_col)

        # delta badge for changed blocks
        if i in changes:
            dv = changes[i]
            txt = f"+{dv}" if dv > 0 else str(dv)
            bcol = GREEN if dv > 0 else RED
            bw = max(24, int(tw * 0.30))
            bh = max(15, int(tw * 0.19))
            bx0 = x0 + 4
            by0 = y1 - bh - 3
            d.rounded_rectangle((bx0, by0, bx0 + bw, by0 + bh), radius=bh // 2,
                                fill=(8, 13, 25), outline=bcol, width=1)
            bb = d.textbbox((0, 0), txt, font=f_delta)
            d.text((bx0 + (bw - (bb[2] - bb[0])) / 2, by0 + (bh - (bb[3] - bb[1])) / 2 - bb[1] - 1),
                   txt, font=f_delta, fill=bcol)

    # ---------- footer ----------
    d.rectangle((0, H - FOOTER_H, W, H), fill=PANEL)
    d.line((0, H - FOOTER_H, W, H - FOOTER_H), fill=(35, 49, 77), width=1)
    if impossible:
        d.text((34, H - FOOTER_H + 19), "无解（已证明）：任意有限长度均不可达 · 详见 CERTIFICATION.md",
               font=f_sub, fill=(255, 205, 214))
    elif step_info is not None:
        b = blocks[step_info["j"]]
        type_zh = {168: "普通", 132: "Link", 164: "MoveBlock", 95: "Color"}.get(lv.types[step_info["j"]], str(lv.types[step_info["j"]]))
        win_txt = " · WIN" if step_info.get("win") else ""
        left = f"第 {step} 步：点击 #{step_info['j']}（{type_zh}）· parity {step_info['pBefore']}→{step_info['pAfter']} · checked=true{win_txt}"
        d.text((34, H - FOOTER_H + 19), left, font=f_sub, fill=TEXT if not step_info.get("win") else GREEN)
        right = f"length {solution_len}"
        rb = d.textbbox((0, 0), right, font=f_mono)
        d.text((W - 34 - (rb[2] - rb[0]), H - FOOTER_H + 20), right, font=f_mono, fill=MUTED)
    else:
        left = f"初始状态 · 共 {solution_len} 步 · 点击序列直接回放"
        d.text((34, H - FOOTER_H + 19), left, font=f_sub, fill=MUTED)
        right = f"N={lv.N} blocks · {cols}×{rows}"
        rb = d.textbbox((0, 0), right, font=f_mono)
        d.text((W - 34 - (rb[2] - rb[0]), H - FOOTER_H + 20), right, font=f_mono, fill=MUTED)

    if pulse:
        d.rectangle((2, 2, W - 3, H - 3), outline=RED, width=3)
    return img


def build_level_gif(n: int, raw_levels, solutions, progress, out_dir: Path):
    lv = Level(n)
    raw = raw_levels[str(n)]
    seq = solutions.get(str(n))
    rec = progress.get(str(n), {})
    optimal = bool(rec.get("optimal"))
    impossible = seq is None
    frames = []
    durations = []

    if impossible:
        st = lv.init
        par = 0
        for k in range(2):
            frames.append(make_frame(lv, raw, st, None, 0, par, None, 0, optimal, True, 0, pulse=(k == 1)))
            durations.append(1400)
        # add a brighter red banner frame for a subtle pulse
        # (reuse first frame; GIF still loops as a short proof card)
    else:
        total = len(seq)
        opt = optimal
        frames.append(make_frame(lv, raw, lv.init, None, 0, 0, None, total, opt, False, total))
        durations.append(900)
        st, par = lv.init, 0
        for idx, j in enumerate(seq):
            prev = st
            ns, np, checked, win = lv.apply(st, par, j)
            if not checked:
                raise RuntimeError(f"Lv{n}: invalid click {j} at step {idx + 1}")
            st, par = ns, np
            info = {"j": j, "pBefore": par ^ 1, "pAfter": par, "checked": checked, "win": win}
            # pAfter is parity after toggle; par^1 is parity before when every step toggles
            info["pBefore"] = 1 - par  # since parity toggles every checked step
            frames.append(make_frame(lv, raw, st, prev, idx + 1, par, info, total, opt, False, total))
            durations.append(760 if idx + 1 < total else 1700)
        if not lv.is_goal(st, par):
            raise RuntimeError(f"Lv{n}: final state is not goal")

    out_path = out_dir / f"lv{n:02d}.gif"
    # optimize with a shared adaptive palette to keep files modest
    pal_frames = []
    for im in frames:
        pal_frames.append(im.quantize(colors=96, method=Image.MEDIANCUT, dither=Image.NONE))
    pal_frames[0].save(
        out_path,
        save_all=True,
        append_images=pal_frames[1:],
        duration=durations,
        loop=0,
        optimize=True,
        disposal=2,
    )
    return out_path, len(frames), out_path.stat().st_size


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", default=str(ROOT / "gifs"))
    ap.add_argument("--levels", default="")
    args = ap.parse_args()
    raw_levels = json.loads((ROOT / "data" / "levels.json").read_text(encoding="utf8"))
    solutions = json.loads((ROOT / "data" / "solutions.json").read_text(encoding="utf8"))
    progress = json.loads((ROOT / "data" / "optimal_progress.json").read_text(encoding="utf8"))
    out_dir = Path(args.out)
    out_dir.mkdir(parents=True, exist_ok=True)
    if args.levels:
        levels = [int(x) for x in args.levels.split(",") if x.strip()]
    else:
        levels = list(range(1, 81))
    t0 = time.time()
    total_bytes = 0
    for n in levels:
        path, nfr, size = build_level_gif(n, raw_levels, solutions, progress, out_dir)
        total_bytes += size
        print(f"wrote {path.name}: frames={nfr} size={size / 1024:.1f} KiB", flush=True)
    print(f"done {len(levels)} levels, {total_bytes / 1048576:.2f} MiB, {time.time() - t0:.1f}s")


if __name__ == "__main__":
    main()
