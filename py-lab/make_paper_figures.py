#!/usr/bin/env python3
"""Generate publication-grade vector PDF figures (and temporary PNG previews) for the paper.

Outputs (headless Agg backend, Computer Modern serif typography, Okabe-Ito palette):
  1. paper/figures/fig_champion_steps.pdf        (3x3 grid, T_0..T_8 of reduced n=14 ell*=8 counterexample)
  2. paper/figures/fig_half_zipper_mechanism.pdf (4-panel horizontal strip of k=6 Half-Zipper)
  3. paper/figures/fig_scaling_plot.pdf          (d_p^happy vs d_p^free across k=5..10)
"""

from __future__ import annotations

import os

os.environ.setdefault("MPLBACKEND", "Agg")
os.environ.setdefault("MPLCONFIGDIR", "/tmp/mplconfig")

import json
import math
from pathlib import Path
from typing import Sequence

import matplotlib

matplotlib.use("Agg", force=True)

import matplotlib.lines as mlines
import matplotlib.pyplot as plt
from matplotlib.axes import Axes

from verify_independent import (
    Edge,
    GeometryContext,
    Point,
    parse_edges,
    parse_points,
)

# Publication typography matching LaTeX Computer Modern
plt.rcParams.update(
    {
        "font.family": "serif",
        "font.serif": ["DejaVu Serif", "Computer Modern Roman", "Times New Roman"],
        "mathtext.fontset": "cm",
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
        "axes.linewidth": 0.8,
        "savefig.bbox": "tight",
        "savefig.pad_inches": 0.06,
    }
)

# Colorblind-friendly Okabe-Ito-based semantic palette
C_HAPPY = "#009E73"       # bluish green: intact interior happy edge
C_HAPPY_BRK = "#CC297A"   # strong magenta: happy edge being broken now
C_HAPPY_MISS = "#E69F00"  # amber/orange: broken happy edge (missing)
C_OLD = "#D55E00"         # vermilion: flipped-out non-happy diagonal
C_NEW = "#0072B2"         # vivid blue: flipped-in non-happy diagonal
C_HULL = "#1F2933"        # dark charcoal: convex hull
C_OTHER = "#B8C0C8"       # light cool gray: passive triangulation edge


def _compute_label_offsets(
    points: Sequence[Point],
    base_dist: float = 9.5,
    close_frac: float = 0.065,
    repulse: float = 6.5,
) -> list[tuple[float, float]]:
    xs = [p[0] for p in points]
    ys = [p[1] for p in points]
    cx = sum(xs) / len(xs)
    cy = sum(ys) / len(ys)
    span = max(max(xs) - min(xs), max(ys) - min(ys), 1.0)
    offsets: list[list[float]] = []
    for x, y in points:
        dx = x - cx
        dy = y - cy
        norm = math.hypot(dx, dy)
        if norm > 1e-9:
            offsets.append([base_dist * dx / norm, base_dist * dy / norm])
        else:
            offsets.append([base_dist * 0.7, base_dist * 0.7])
    for i in range(len(points)):
        for j in range(i + 1, len(points)):
            dist = math.hypot(points[i][0] - points[j][0], points[i][1] - points[j][1])
            if dist < close_frac * span:
                dx = points[j][0] - points[i][0]
                dy = points[j][1] - points[i][1]
                d = math.hypot(dx, dy) or 1.0
                offsets[i][0] -= repulse * dx / d
                offsets[i][1] -= repulse * dy / d
                offsets[j][0] += repulse * dx / d
                offsets[j][1] += repulse * dy / d
    return [(ox, oy) for ox, oy in offsets]


def _draw_panel(
    ax: Axes,
    points: Sequence[Point],
    hull_edges: frozenset[Edge],
    edges: frozenset[Edge],
    happy_edges: frozenset[Edge],
    outgoing_old: frozenset[Edge],
    incoming_new: frozenset[Edge],
    title: str,
    subtitle: str = "",
    labels: Sequence[str] | None = None,
    custom_offsets: Sequence[tuple[float, float]] | None = None,
    label_fontsize: float = 8.0,
    dot_size: float = 28.0,
) -> None:
    interior_happy = happy_edges - hull_edges
    missing_happy = interior_happy - edges

    # 1. Missing (currently broken) happy edges
    for u, v in sorted(missing_happy):
        x0, y0 = points[u]
        x1, y1 = points[v]
        ax.plot(
            [x0, x1],
            [y0, y1],
            color=C_HAPPY_MISS,
            linestyle=(0, (2.2, 1.8)),
            linewidth=2.3,
            alpha=0.95,
            zorder=4,
        )

    # 2. Present edges
    for e in sorted(edges):
        u, v = e
        x0, y0 = points[u]
        x1, y1 = points[v]
        is_hull = e in hull_edges
        is_happy = e in interior_happy
        is_old = e in outgoing_old
        is_new = e in incoming_new

        if is_happy and is_old:
            ax.plot([x0, x1], [y0, y1], color=C_HAPPY_BRK, ls="--", lw=2.8, zorder=6)
        elif is_happy and is_new:
            ax.plot([x0, x1], [y0, y1], color=C_HAPPY, ls="-", lw=3.0, zorder=6)
        elif is_happy:
            ax.plot([x0, x1], [y0, y1], color=C_HAPPY, ls="-", lw=2.3, zorder=5)
        elif is_old:
            ax.plot([x0, x1], [y0, y1], color=C_OLD, ls="--", lw=1.9, zorder=4)
        elif is_new:
            ax.plot([x0, x1], [y0, y1], color=C_NEW, ls="-", lw=2.1, zorder=4)
        elif is_hull:
            ax.plot([x0, x1], [y0, y1], color=C_HULL, ls="-", lw=1.5, zorder=3)
        else:
            ax.plot([x0, x1], [y0, y1], color=C_OTHER, ls="-", lw=0.95, zorder=2)

    xs = [p[0] for p in points]
    ys = [p[1] for p in points]
    ax.scatter(xs, ys, s=dot_size, color="#111111", edgecolor="white", linewidth=0.6, zorder=7)

    offsets = custom_offsets if custom_offsets is not None else _compute_label_offsets(points)
    text_labels = labels if labels is not None else [str(i) for i in range(len(points))]
    for idx, (x, y) in enumerate(points):
        ox, oy = offsets[idx]
        ax.annotate(
            text_labels[idx],
            (x, y),
            xytext=(ox, oy),
            textcoords="offset points",
            ha="center",
            va="center",
            fontsize=label_fontsize,
            color="#111111",
            bbox={"boxstyle": "round,pad=0.10", "fc": "white", "ec": "none", "alpha": 0.82},
            zorder=8,
        )

    ax.margins(x=0.14, y=0.14)
    ax.set_aspect("equal", adjustable="datalim")
    ax.set_xticks([])
    ax.set_yticks([])
    for spine in ax.spines.values():
        spine.set_edgecolor("#D4D8DD")
        spine.set_linewidth(0.75)

    # Two-line title with generous breathing room for superscripts/subscripts
    ax.set_title(title, fontsize=9.8, fontweight="bold", pad=19 if subtitle else 5)
    if subtitle:
        ax.text(
            0.5,
            1.015,
            subtitle,
            transform=ax.transAxes,
            ha="center",
            va="bottom",
            fontsize=7.6,
            color="#334E68",
        )


def _legend_handles() -> list[mlines.Line2D]:
    return [
        mlines.Line2D([], [], color=C_HAPPY, lw=2.3, label="Interior happy edge"),
        mlines.Line2D([], [], color=C_HAPPY_BRK, lw=2.6, ls="--", label="Happy edge broken next"),
        mlines.Line2D([], [], color=C_HAPPY_MISS, lw=2.3, ls=(0, (2.2, 1.8)), label="Missing happy edge"),
        mlines.Line2D([], [], color=C_OLD, lw=1.9, ls="--", label="Flipped-out diagonal"),
        mlines.Line2D([], [], color=C_NEW, lw=2.1, ls="-", label="Flipped-in diagonal"),
        mlines.Line2D([], [], color=C_HULL, lw=1.5, label="Convex hull"),
    ]


def make_fig_champion_steps(out_pdf: Path, preview_png: Path) -> None:
    data = json.loads(Path("artifacts/witness_minimized.json").read_text(encoding="utf-8"))
    pts = parse_points(data["points"])
    ctx = GeometryContext(pts)
    t0 = parse_edges(data["t0"], ctx.n)
    t_target = parse_edges(data["t_target"], ctx.n)
    happy_edges = t0 & t_target
    interior_happy = happy_edges - ctx.hull_edges

    tri_seq = [parse_edges(t, ctx.n) for t in data["free_states"]]
    ok, msg, flips_list = ctx.verify_parallel_path(tri_seq)
    assert ok, f"Invalid champion path: {msg}"
    assert len(tri_seq) == 9

    # Fine-tuned offsets for the 14 champion vertices so zero labels ever touch edges or each other
    offsets = list(_compute_label_offsets(pts, base_dist=9.5, close_frac=0.065, repulse=7.0))
    # Explicit crisp tweaks for close pairs: (1,2), (4,5), (7,8), (0,12)
    offsets[1] = (-10.0, -3.5)
    offsets[2] = (1.5, 9.5)
    offsets[3] = (-2.0, 9.5)
    offsets[4] = (-5.5, 9.5)
    offsets[5] = (6.5, 8.5)
    offsets[6] = (-10.0, -2.0)
    offsets[7] = (-3.0, -9.5)
    offsets[8] = (2.0, -9.5)
    offsets[9] = (0.0, -10.0)
    offsets[10] = (-2.0, -10.0)
    offsets[11] = (-4.0, -10.0)
    offsets[12] = (6.5, -8.5)
    offsets[0] = (9.5, 2.0)
    offsets[13] = (-11.0, 0.0)

    fig, axes_raw = plt.subplots(3, 3, figsize=(10.5, 10.6), squeeze=False)
    axes = [axes_raw[r][c] for r in range(3) for c in range(3)]

    for idx, tri in enumerate(tri_seq):
        outgoing = frozenset(oe for oe, _ in flips_list[idx]) if idx < len(flips_list) else frozenset()
        incoming = frozenset(ne for _, ne in flips_list[idx - 1]) if idx > 0 else frozenset()
        broken_now = sorted(interior_happy - tri)
        if idx == 0:
            title = r"$T_0$ (initial)"
        elif idx == 8:
            title = r"$T_8$ (target, all happy restored)"
        else:
            title = rf"$T_{{{idx}}}$"

        sub_parts: list[str] = []
        if idx < len(flips_list):
            sub_parts.append(f"{len(flips_list[idx])} flips next")
        if broken_now:
            bstr = ", ".join(f"{u}–{v}" for u, v in broken_now)
            sub_parts.append(f"broken: {{{bstr}}}")
        elif idx == 8:
            sub_parts.append(r"$d_p^{\mathrm{free}}=8 < 9=d_p^{\mathrm{happy}}$")
        subtitle = "  |  ".join(sub_parts)

        _draw_panel(
            ax=axes[idx],
            points=pts,
            hull_edges=ctx.hull_edges,
            edges=tri,
            happy_edges=happy_edges,
            outgoing_old=outgoing,
            incoming_new=incoming,
            title=title,
            subtitle=subtitle,
            custom_offsets=offsets,
            label_fontsize=7.8,
            dot_size=24.0,
        )

    fig.legend(
        handles=_legend_handles(),
        loc="lower center",
        ncol=3,
        frameon=True,
        edgecolor="#CBD2D9",
        fontsize=8.5,
        bbox_to_anchor=(0.5, 0.008),
    )
    fig.subplots_adjust(left=0.02, right=0.98, top=0.945, bottom=0.075, wspace=0.12, hspace=0.26)

    out_pdf.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_pdf, format="pdf")
    fig.savefig(preview_png, format="png", dpi=180)
    plt.close(fig)


def make_fig_half_zipper_mechanism(out_pdf: Path, preview_png: Path) -> None:
    data = json.loads(Path("artifacts/witness_zipper_clean_k6_n16.json").read_text(encoding="utf-8"))
    pts = parse_points(data["points"])
    ctx = GeometryContext(pts)
    t0 = parse_edges(data["t0"], ctx.n)
    t_target = parse_edges(data["t_target"], ctx.n)
    happy_edges = t0 & t_target

    tri_seq = [parse_edges(t, ctx.n) for t in data["path"]]
    ok, msg, flips_list = ctx.verify_parallel_path(tri_seq)
    assert ok, f"Invalid k=6 zipper path: {msg}"
    assert len(tri_seq) == 12

    # Mathematical labels matching Theorem 3: 0..6 -> u_0..u_6, 7..13 -> l_0..l_6, 14 -> a, 15 -> b
    labels = [rf"$u_{i}$" for i in range(7)] + [rf"$\ell_{i}$" for i in range(7)] + [r"$a$", r"$b$"]
    # Clean outward offsets tailored to the parabola geometry
    offsets: list[tuple[float, float]] = [
        (-8.5, 8.0),   # u_0
        (-2.5, 10.0),  # u_1
        (-2.0, 10.0),  # u_2
        (-2.0, 10.0),  # u_3
        (-2.0, 10.0),  # u_4
        (-2.0, 10.0),  # u_5
        (7.0, 8.0),    # u_6
        (-8.5, -8.5),  # l_0
        (-2.5, -10.5), # l_1
        (-2.0, -10.5), # l_2
        (-2.0, -10.5), # l_3
        (-2.0, -10.5), # l_4
        (-2.0, -10.5), # l_5
        (7.0, -8.5),   # l_6
        (10.0, 0.0),   # a
        (-10.5, 0.0),  # b
    ]

    # 4 key snapshots telling the entire proof story: T_0, T_1, T_5 (after ab -> u_3 l_3), T_11
    snapshots = [
        (
            0,
            r"(a) $T_0$: double concave fan",
            r"Break $u_0\ell_0 \to ab$ ($F_0$)",
        ),
        (
            1,
            r"(b) $T_1$: after $u_0\ell_0 \to ab$",
            r"Peel $U,L$ at $2$/round ($F_1$–$F_3$)",
        ),
        (
            5,
            r"(c) $T_5$: after $ab \to u_3\ell_3$",
            r"Both halves clear in parallel ($F_5$–$F_{10}$)",
        ),
        (
            11,
            r"(d) $T_{11}$: target ($u_0\ell_0$ restored)",
            r"$d_p^{\mathrm{free}} = 11 < 12 = d_p^{\mathrm{happy}}$",
        ),
    ]

    fig, axes_raw = plt.subplots(1, 4, figsize=(13.2, 4.1), squeeze=False)
    axes = axes_raw[0]

    for ax, (idx, title, subtitle) in zip(axes, snapshots):
        tri = tri_seq[idx]
        outgoing = frozenset(oe for oe, _ in flips_list[idx]) if idx < len(flips_list) else frozenset()
        incoming = frozenset(ne for _, ne in flips_list[idx - 1]) if idx > 0 else frozenset()
        _draw_panel(
            ax=ax,
            points=pts,
            hull_edges=ctx.hull_edges,
            edges=tri,
            happy_edges=happy_edges,
            outgoing_old=outgoing,
            incoming_new=incoming,
            title=title,
            subtitle=subtitle,
            labels=labels,
            custom_offsets=offsets,
            label_fontsize=8.3,
            dot_size=22.0,
        )

    fig.legend(
        handles=_legend_handles(),
        loc="lower center",
        ncol=6,
        frameon=True,
        edgecolor="#CBD2D9",
        fontsize=8.0,
        bbox_to_anchor=(0.5, 0.01),
    )
    fig.subplots_adjust(left=0.015, right=0.985, top=0.84, bottom=0.14, wspace=0.09)

    out_pdf.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_pdf, format="pdf")
    fig.savefig(preview_png, format="png", dpi=180)
    plt.close(fig)


def make_fig_scaling_plot(out_pdf: Path, preview_png: Path) -> None:
    rows = json.loads(Path("artifacts/zipper_scaling_table.json").read_text(encoding="utf-8"))
    ks = [r["k"] for r in rows]
    ns = [r["n"] for r in rows]
    d_free = [r["d_free"] for r in rows]
    d_happy = [r["d_happy"] for r in rows]
    gaps = [r["gap"] for r in rows]

    fig, ax = plt.subplots(figsize=(6.2, 3.85))

    # Shaded separation region for k >= 6 (starting at intersection/separation point k=5)
    ax.fill_between(
        ks,
        d_free,
        d_happy,
        where=[dh > df for dh, df in zip(d_happy, d_free)],
        interpolate=True,
        color=C_NEW,
        alpha=0.11,
        zorder=1,
    )

    ax.plot(
        ks,
        d_happy,
        color=C_OLD,
        lw=2.2,
        marker="o",
        markersize=6.2,
        label=r"$d_p^{\mathrm{happy}}(k) = 2k$  (happy-preserving)",
        zorder=4,
    )
    ax.plot(
        ks,
        d_free,
        color=C_NEW,
        lw=2.2,
        marker="s",
        markersize=5.8,
        label=r"$d_p^{\mathrm{free}}(k) \leq \lceil 3k/2 \rceil + 2$  (exact for $k = 5\dots 10$)",
        zorder=4,
    )

    # Annotate exact gaps for k = 6..10
    for k, df, dh, g in zip(ks, d_free, d_happy, gaps):
        if g > 0:
            ax.annotate(
                "",
                xy=(k, dh - 0.18),
                xytext=(k, df + 0.18),
                arrowprops={"arrowstyle": "<->", "color": "#486581", "lw": 1.0, "shrinkA": 0, "shrinkB": 0},
                zorder=3,
            )
            mid_y = 0.5 * (df + dh)
            ax.text(
                k + 0.11,
                mid_y,
                f"+{g}",
                ha="left",
                va="center",
                fontsize=8.6,
                fontweight="bold",
                color="#102A43",
                bbox={"boxstyle": "round,pad=0.14", "fc": "white", "ec": "none", "alpha": 0.85},
                zorder=5,
            )
        else:
            ax.text(
                k + 0.08,
                df - 0.55,
                "tie (10 = 10)",
                ha="left",
                va="top",
                fontsize=7.8,
                color="#486581",
            )

    # Asymptotic summary callout box in lower-right open space
    ax.text(
        0.97,
        0.07,
        "Half-Zipper family ($n = 2k + 4$, 1 broken happy edge):\n"
        r"$\Delta(k) = d_p^{\mathrm{happy}} - d_p^{\mathrm{free}} \geq \lfloor k/2 \rfloor - 2 = \Omega(n)$"
        "\n"
        r"$\liminf_{k\to\infty}\, d_p^{\mathrm{happy}}(k) / d_p^{\mathrm{free}}(k) \geq 4/3$",
        transform=ax.transAxes,
        ha="right",
        va="bottom",
        fontsize=8.2,
        color="#102A43",
        bbox={"boxstyle": "round,pad=0.45", "fc": "#F7FAFC", "ec": "#BCCCDC", "lw": 0.9},
        zorder=5,
    )

    ax.set_xlabel(r"Chain length parameter $k$", fontsize=10.0)
    ax.set_ylabel("Exact parallel flip distance (rounds)", fontsize=10.0)
    ax.set_xticks(ks)
    ax.set_xlim(4.7, 10.65)
    ax.set_ylim(8.6, 21.4)
    ax.set_yticks(range(10, 22, 2))
    ax.grid(True, linestyle=":", linewidth=0.7, color="#D9E2EC", zorder=0)
    ax.legend(loc="upper left", frameon=True, edgecolor="#CBD2D9", fontsize=8.4)

    # Secondary top x-axis for n = 2k + 4
    ax_top = ax.twiny()
    ax_top.set_xlim(ax.get_xlim())
    ax_top.set_xticks(ks)
    ax_top.set_xticklabels([str(n) for n in ns], fontsize=9.0)
    ax_top.set_xlabel(r"Point-set size $n = 2k + 4$", fontsize=9.5, labelpad=6)

    out_pdf.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_pdf, format="pdf")
    fig.savefig(preview_png, format="png", dpi=180)
    plt.close(fig)


def main() -> int:
    fig_dir = Path("paper/figures")
    tmp_dir = Path("/tmp/paper_fig_previews")
    tmp_dir.mkdir(parents=True, exist_ok=True)

    make_fig_champion_steps(
        fig_dir / "fig_champion_steps.pdf",
        tmp_dir / "fig_champion_steps.png",
    )
    make_fig_half_zipper_mechanism(
        fig_dir / "fig_half_zipper_mechanism.pdf",
        tmp_dir / "fig_half_zipper_mechanism.png",
    )
    make_fig_scaling_plot(
        fig_dir / "fig_scaling_plot.pdf",
        tmp_dir / "fig_scaling_plot.png",
    )
    for name in (
        "fig_champion_steps.pdf",
        "fig_half_zipper_mechanism.pdf",
        "fig_scaling_plot.pdf",
    ):
        p = fig_dir / name
        print(f"Generated {p} ({p.stat().st_size:,} bytes)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
