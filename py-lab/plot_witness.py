#!/usr/bin/env python3
"""Headless SVG/PNG visualizer for triangulation pairs and multi-round parallel flip paths.

Always forces matplotlib's Agg backend before importing pyplot so it never attempts
to open X11/WSLg display windows.
"""

from __future__ import annotations

import os

os.environ.setdefault("MPLBACKEND", "Agg")
os.environ.setdefault("MPLCONFIGDIR", "/tmp/mplconfig")

import argparse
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
    canon_edge,
    exact_parallel_distance_sat,
    parse_edges,
    parse_points,
)


def _draw_triangulation_panel(
    ax: Axes,
    points: Sequence[Point],
    hull_edges: frozenset[Edge],
    edges: frozenset[Edge],
    happy_edges: frozenset[Edge],
    outgoing_old: frozenset[Edge],
    incoming_new: frozenset[Edge],
    title: str,
    subtitle: str = "",
) -> None:
    """Render one triangulation state onto `ax` with semantic color coding:
    - Happy edges (intact): bold green
    - Broken happy edges (currently missing OR about to be flipped out): bold magenta/orange
    - Flipped old diagonals (outgoing non-happy): dashed red
    - Newly created diagonals (incoming non-happy): solid blue
    - Convex hull edges: dark slate border
    - Other triangulation edges: thin neutral gray
    """
    interior_happy = happy_edges - hull_edges
    missing_happy = interior_happy - edges

    # 1. Draw missing (currently broken) happy edges as ghost orange/magenta dotted segments
    for u, v in sorted(missing_happy):
        x0, y0 = points[u]
        x1, y1 = points[v]
        ax.plot(
            [x0, x1],
            [y0, y1],
            color="#ff7f0e",
            linestyle=":",
            linewidth=2.6,
            alpha=0.95,
            zorder=4,
        )

    # 2. Draw present edges layered by semantic category
    for e in sorted(edges):
        u, v = e
        x0, y0 = points[u]
        x1, y1 = points[v]
        is_hull = e in hull_edges
        is_happy = e in interior_happy
        is_old = e in outgoing_old
        is_new = e in incoming_new

        if is_happy and is_old:
            # Happy edge about to be broken in this round!
            ax.plot(
                [x0, x1],
                [y0, y1],
                color="#e7298a",
                linestyle="--",
                linewidth=3.0,
                zorder=6,
            )
        elif is_happy and is_new:
            # Happy edge just restored in this round!
            ax.plot(
                [x0, x1],
                [y0, y1],
                color="#009e73",
                linestyle="-",
                linewidth=3.2,
                zorder=6,
            )
        elif is_happy:
            ax.plot(
                [x0, x1],
                [y0, y1],
                color="#2ca02c",
                linestyle="-",
                linewidth=2.6,
                zorder=5,
            )
        elif is_old:
            ax.plot(
                [x0, x1],
                [y0, y1],
                color="#d62728",
                linestyle="--",
                linewidth=2.0,
                zorder=4,
            )
        elif is_new:
            ax.plot(
                [x0, x1],
                [y0, y1],
                color="#1f77b4",
                linestyle="-",
                linewidth=2.2,
                zorder=4,
            )
        elif is_hull:
            ax.plot(
                [x0, x1],
                [y0, y1],
                color="#222222",
                linestyle="-",
                linewidth=1.8,
                zorder=3,
            )
        else:
            ax.plot(
                [x0, x1],
                [y0, y1],
                color="#999999",
                linestyle="-",
                linewidth=1.1,
                zorder=2,
            )

    # 3. Plot vertices and labels
    xs = [p[0] for p in points]
    ys = [p[1] for p in points]
    ax.scatter(xs, ys, s=36, color="#111111", edgecolor="white", linewidth=0.7, zorder=7)

    cx = sum(xs) / len(xs)
    cy = sum(ys) / len(ys)
    span = max(max(xs) - min(xs), max(ys) - min(ys), 1.0)
    offsets: list[list[float]] = []
    for idx, (x, y) in enumerate(points):
        dx = x - cx
        dy = y - cy
        norm = math.hypot(dx, dy)
        if norm > 1e-9:
            offsets.append([9.0 * dx / norm, 9.0 * dy / norm])
        else:
            offsets.append([6.0, 6.0])
    # Separate labels of very close point pairs (e.g., (0,71) and (1,72))
    for i in range(len(points)):
        for j in range(i + 1, len(points)):
            dist = math.hypot(points[i][0] - points[j][0], points[i][1] - points[j][1])
            if dist < 0.06 * span:
                dx = points[j][0] - points[i][0]
                dy = points[j][1] - points[i][1]
                d = math.hypot(dx, dy) or 1.0
                offsets[i][0] -= 6.0 * dx / d
                offsets[i][1] -= 6.0 * dy / d
                offsets[j][0] += 6.0 * dx / d
                offsets[j][1] += 6.0 * dy / d

    for idx, (x, y) in enumerate(points):
        ox, oy = offsets[idx]
        ax.annotate(
            str(idx),
            (x, y),
            xytext=(ox, oy),
            textcoords="offset points",
            ha="center",
            va="center",
            fontsize=8,
            fontweight="bold",
            color="#111111",
            bbox={"boxstyle": "round,pad=0.12", "fc": "white", "ec": "none", "alpha": 0.80},
            zorder=8,
        )

    ax.margins(x=0.10, y=0.10)
    ax.set_aspect("equal", adjustable="datalim")
    full_title = f"{title}\n{subtitle}" if subtitle else title
    ax.set_title(full_title, fontsize=10, fontweight="bold", pad=6)
    ax.set_xticks([])
    ax.set_yticks([])
    for spine in ax.spines.values():
        spine.set_edgecolor("#cccccc")


def render_instance_or_path(
    name: str,
    points: Sequence[Point],
    t0: frozenset[Edge],
    t_target: frozenset[Edge],
    out_prefix: Path,
    tri_seq: Sequence[frozenset[Edge]] | None = None,
    flips_seq: Sequence[Sequence[tuple[Edge, Edge]]] | None = None,
    formats: Sequence[str] = ("svg", "png"),
    dpi: int = 160,
) -> list[Path]:
    """Render either a (T_0, T_target) pair or a full multi-round sequence T_0..T_ell."""
    ctx = GeometryContext(points)
    happy_edges = t0 & t_target
    interior_happy = happy_edges - ctx.hull_edges

    if tri_seq is not None and len(tri_seq) >= 2:
        panels = list(tri_seq)
        if flips_seq is None:
            ok, msg, inferred = ctx.verify_parallel_path(panels)
            if not ok:
                raise ValueError(f"Cannot render invalid path: {msg}")
            flips_list = inferred
        else:
            flips_list = [list(r) for r in flips_seq]
        mode_path = True
    else:
        panels = [t0, t_target]
        flips_list = []
        mode_path = False

    num_panels = len(panels)
    ncols = 3 if num_panels in (5, 6, 9) else min(num_panels, 4)
    nrows = math.ceil(num_panels / ncols)

    fig, axes_raw = plt.subplots(
        nrows,
        ncols,
        figsize=(4.6 * ncols, 4.4 * nrows + 0.8),
        squeeze=False,
    )
    axes = [axes_raw[r][c] for r in range(nrows) for c in range(ncols)]

    for idx, tri in enumerate(panels):
        ax = axes[idx]
        if mode_path:
            outgoing_old = (
                frozenset(oe for oe, _ in flips_list[idx]) if idx < len(flips_list) else frozenset()
            )
            incoming_new = (
                frozenset(ne for _, ne in flips_list[idx - 1]) if idx > 0 else frozenset()
            )
            broken_now = sorted(interior_happy - tri)
            if idx == 0:
                title = f"Round 0 (T_0)"
            elif idx == num_panels - 1:
                title = f"Round {idx} (T_target)"
            else:
                title = f"Round {idx}"
            sub_parts: list[str] = []
            if idx < len(flips_list):
                sub_parts.append(f"next flips: {len(flips_list[idx])}")
            if broken_now:
                sub_parts.append(f"broken happy: {broken_now}")
            subtitle = " | ".join(sub_parts)
        else:
            outgoing_old = t0 - t_target if idx == 0 else frozenset()
            incoming_new = t_target - t0 if idx == 1 else frozenset()
            title = "Initial T_0" if idx == 0 else "Target T_target"
            subtitle = (
                f"diff edges: {len(t0 - t_target)}" if idx == 0 else f"int. happy: {len(interior_happy)}"
            )

        _draw_triangulation_panel(
            ax=ax,
            points=points,
            hull_edges=ctx.hull_edges,
            edges=tri,
            happy_edges=happy_edges,
            outgoing_old=outgoing_old,
            incoming_new=incoming_new,
            title=title,
            subtitle=subtitle,
        )

    for unused in axes[num_panels:]:
        unused.axis("off")

    legend_handles = [
        mlines.Line2D([], [], color="#2ca02c", lw=2.6, label="Interior happy edge"),
        mlines.Line2D([], [], color="#d62728", lw=2.0, ls="--", label="Old diagonal (flipped out)"),
        mlines.Line2D([], [], color="#1f77b4", lw=2.2, ls="-", label="New diagonal (flipped in)"),
        mlines.Line2D([], [], color="#e7298a", lw=2.8, ls="--", label="Happy edge being broken"),
        mlines.Line2D([], [], color="#ff7f0e", lw=2.6, ls=":", label="Broken happy edge (missing)"),
        mlines.Line2D([], [], color="#222222", lw=1.8, label="Convex hull edge"),
    ]
    fig.legend(
        handles=legend_handles,
        loc="lower center",
        ncol=3,
        frameon=True,
        fontsize=8.5,
        bbox_to_anchor=(0.5, 0.01),
    )

    header = f"{name}  (n={ctx.n}, h={ctx.h}, interior happy={len(interior_happy)}"
    if mode_path:
        header += f", rounds={num_panels - 1})"
    else:
        header += ")"
    fig.suptitle(header, fontsize=12, fontweight="bold", y=0.99)
    fig.tight_layout(rect=(0.0, 0.08, 1.0, 0.95))

    out_prefix.parent.mkdir(parents=True, exist_ok=True)
    written: list[Path] = []
    for fmt in formats:
        fmt_clean = fmt.lower().lstrip(".")
        target = out_prefix.with_suffix(f".{fmt_clean}")
        save_kwargs = {"format": fmt_clean}
        if fmt_clean == "png":
            save_kwargs["dpi"] = dpi
        fig.savefig(target, **save_kwargs)
        written.append(target)

    plt.close(fig)
    return written


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Render triangulation pair or multi-round parallel flip sequence to SVG/PNG."
    )
    parser.add_argument("input_json", type=Path, help="Instance JSON, witness JSON, or batch JSON")
    parser.add_argument(
        "--out",
        type=Path,
        default=None,
        help="Output path prefix (without extension). Defaults to artifacts/plot_<name>",
    )
    parser.add_argument(
        "--index",
        type=int,
        default=0,
        help="If input_json is a list of instances, index to render (default: 0)",
    )
    parser.add_argument(
        "--name",
        type=str,
        default=None,
        help="If input_json is a list of instances, select entry by exact name",
    )
    parser.add_argument(
        "--solve",
        action="store_true",
        help="If no path is embedded in JSON, solve optimal SAT_free path and plot all rounds",
    )
    parser.add_argument(
        "--solve-happy",
        action="store_true",
        help="If no path is embedded in JSON, solve optimal SAT_happy path and plot all rounds",
    )
    parser.add_argument(
        "--formats",
        nargs="+",
        default=["svg", "png"],
        help="Output formats (default: svg png)",
    )
    parser.add_argument(
        "--title",
        type=str,
        default=None,
        help="Optional override for the figure title header (defaults to JSON 'name')",
    )
    parser.add_argument("--max-depth", type=int, default=16, help="Max SAT depth when --solve is used")
    args = parser.parse_args(argv)

    data = json.loads(args.input_json.read_text(encoding="utf-8"))
    if isinstance(data, list):
        if args.name is not None:
            matches = [d for d in data if d.get("name") == args.name]
            if not matches:
                raise SystemExit(f"No instance named {args.name!r} in {args.input_json}")
            entry = matches[0]
        else:
            entry = data[args.index]
    else:
        entry = data

    inst_name = str(args.title) if args.title is not None else str(entry.get("name", args.input_json.stem))
    points = parse_points(entry["points"])
    ctx = GeometryContext(points)
    t0 = parse_edges(entry["t0"], ctx.n)
    t_target = parse_edges(entry["t_target"], ctx.n)

    raw_path = entry.get("path") or entry.get("triangulations") or entry.get("free_states")
    tri_seq: list[frozenset[Edge]] | None = None
    flips_seq: list[list[tuple[Edge, Edge]]] | None = None

    if raw_path is not None:
        tri_seq = [parse_edges(t, ctx.n) for t in raw_path]
    elif args.solve or args.solve_happy:
        _, res = exact_parallel_distance_sat(
            ctx,
            t0,
            t_target,
            preserve_happy=bool(args.solve_happy),
            max_depth=args.max_depth,
            verify_model=True,
        )
        tri_seq = res.triangulations
        flips_seq = res.flips

    out_prefix = args.out if args.out is not None else Path("artifacts") / f"plot_{inst_name}"
    written = render_instance_or_path(
        name=inst_name,
        points=points,
        t0=t0,
        t_target=t_target,
        out_prefix=out_prefix,
        tri_seq=tri_seq,
        flips_seq=flips_seq,
        formats=args.formats,
    )
    print("Rendered:", ", ".join(str(p) for p in written))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
