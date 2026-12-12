#!/usr/bin/env python3
"""Two pictures of the shape of the compact GRH proof, from the dependency graph.

  (a) every theorem GRH depends on, by reading base (lines of definitions needed to read its statement) and
      proof weight (lines its proof depends on): the waist is the one point in the upper left;
  (b) the profile of the proof: hand-written lines at each distance from GRH, where the distance of a
      declaration is the least number of "uses directly" steps from New.grh down to it.

Input: data/grh_compact_depgraph.tsv, data/grh_compact_waypoints.pkl (written by waypoints.py).
usage: shape_figures.py [outdir=paper]
"""
import collections
import pickle
import sys

import numpy as np

sys.path.insert(0, "scripts")
from waypoints import load, lines  # noqa: E402
from game_depth import kids_fn  # noqa: E402

NAMED = [("New.grh", "GRH"), ("eventually_primeError_le_rpow", "prime bound"),
         ("entireL_ne_zero_of_primeError_le", "Landau criterion"), ("star_inequality", r"$(\star)$"),
         ("Data.exists_family_covolumeSq_le", "Lemma F"), ("Data.short_forms", "A"),
         ("Data.enough_forms", "B"), ("Data.integral_forms_long", "C")]
BLUE, ORANGE, GREY = "#1f4e79", "#d1730f", "#9aa5b1"


def distances(C, root):
    kids = kids_fn(C, "all")
    dist = {root: 0}
    queue = collections.deque([root])
    while queue:
        n = queue.popleft()
        for k in kids(n):
            if k not in dist:
                dist[k] = dist[n] + 1
                queue.append(k)
    return dist


def main():
    outdir = sys.argv[1] if len(sys.argv) > 1 else "paper"
    C = load("data/grh_compact_depgraph.tsv")
    byname = {c["name"]: c["id"] for c in C}
    rows = pickle.load(open("data/grh_compact_waypoints.pkl", "rb"))  # (ndefs, def lines, weight, name, module)
    base = np.array([r[1] for r in rows], dtype=float)
    weight = np.array([r[2] for r in rows], dtype=float)
    names = [r[3] for r in rows]
    total = weight.max()
    print(f"theorems {len(rows)}; total {total:.0f}")
    for cap in (50, 200):
        heavy = [(names[i], int(weight[i])) for i in np.nonzero((base <= cap) & (weight > 0.11 * total))[0]]
        print(f"  reading base <= {cap} and weight > 11%: {heavy}")
    print(f"  theorems with weight >= half of the total: {int((weight >= total / 2).sum())}; "
          f"their least reading base apart from GRH and the prime bound: "
          f"{int(min(b for b, w, n in zip(base, weight, names) if w >= total / 2 and n not in ('New.grh', 'eventually_primeError_le_rpow')))}")

    dist = distances(C, byname["New.grh"])
    prof = collections.Counter()
    cnt = collections.Counter()
    for n, k in dist.items():
        prof[k] += lines(C[n])
        cnt[k] += 1
    depth = max(prof)
    L = np.array([prof[k] for k in range(depth + 1)])
    print(f"declarations {len(dist)}, lines {L.sum()}, greatest distance from GRH {depth}")
    print("  lines by distance:", L.tolist())
    print("  declarations by distance:", [cnt[k] for k in range(depth + 1)])
    cum = np.cumsum(L) / L.sum()
    print(f"  within 8 steps: {100 * cum[8]:.1f}%  within 12: {100 * cum[12]:.1f}%  widest level {L.argmax()} ({L.max()} lines)")
    for nm, lab in NAMED:
        print(f"  distance of {lab:18s} {dist[byname[nm]]}")
    with open("data/shape_profile.tsv", "w") as f:
        f.write("distance_from_GRH\tdeclarations\tlines\n")
        for k in range(depth + 1):
            f.write(f"{k}\t{cnt[k]}\t{prof[k]}\n")

    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    fig, (ax, bx) = plt.subplots(1, 2, figsize=(6.4, 3.5), gridspec_kw={"width_ratios": [1.25, 1]})
    # (a) scatter; reading base 0 (Mathlib only) is drawn at 0.5
    xb = np.where(base < 1, 0.5, base)
    ax.scatter(xb, weight, s=3, color=GREY, alpha=0.45, linewidths=0, rasterized=True)
    ax.set_xscale("log")
    ax.set_yscale("log")
    offs = {"GRH": (6, 2), "prime bound": (7, -9), "Landau criterion": (6, -3), r"$(\star)$": (-7, 6),
            "Lemma F": (-44, -14), "A": (5, -5), "B": (6, -6), "C": (-3, 6)}
    for nm, lab in NAMED:
        i = names.index(nm)
        waist = lab == "prime bound"
        ax.scatter([xb[i]], [weight[i]], s=42 if waist else 16, color=ORANGE if waist else BLUE, zorder=3,
                   edgecolors="white", linewidths=0.6)
        ax.annotate(lab, (xb[i], weight[i]), xytext=offs[lab], textcoords="offset points", fontsize=7.5,
                    color="#222222", fontweight="bold" if waist else "normal")
    ax.axhspan(0.11 * total, total * 1.6, xmin=0, xmax=np.log(200 / 0.35) / np.log(6000 / 0.35), color=ORANGE, alpha=0.07, lw=0)
    ax.text(0.45, 0.13 * total, "cheap to read, heavy to prove:\nonly GRH and the prime bound", fontsize=7, color="#7a4307", va="bottom")
    ax.set_xlim(0.35, 6000)
    ax.set_ylim(1, total * 1.6)
    ax.set_xticks([0.5, 3, 36, 200, 728, 2826])
    ax.set_xticklabels(["0", "3", "36", "200", "728", "2826"], fontsize=7.5)
    ax.minorticks_off()
    ax.tick_params(axis="y", labelsize=7.5)
    ax.set_xlabel("reading base: lines of definitions to read the statement", fontsize=8)
    ax.set_ylabel("proof weight (lines)", fontsize=8)
    ax.set_title(f"(a) the {len(rows):,} theorems under GRH", fontsize=8.5, loc="left")
    # (b) profile, drawn symmetric about a vertical axis; distance increases downwards
    ks = np.arange(depth + 1)
    bx.barh(ks, L, left=-L / 2, height=0.86, color=BLUE, lw=0)
    for k in ks:
        bx.text(L.max() / 2 + 900, k, f"{L[k]:,}", fontsize=6.2, va="center", color="#444444")
    bx.set_ylim(depth + 0.7, -0.9)
    bx.set_xlim(-L.max() / 2 - 600, L.max() / 2 + 4200)
    bx.set_yticks([0, 1, 5, 10, 15, depth])
    bx.tick_params(axis="y", labelsize=7.5)
    bx.set_xticks([])
    bx.set_ylabel("steps below GRH", fontsize=8)
    bx.set_xlabel("width: lines of proof at that distance", fontsize=8)
    bx.text(-L.max() / 2 - 300, 0.4, "GRH, then the\nprime bound", fontsize=7, color="#222222", va="center")
    bx.set_title("(b) the proof by distance from GRH", fontsize=8.5, loc="left")
    for a in (ax, bx):
        for s in ("top", "right"):
            a.spines[s].set_visible(False)
    bx.spines["bottom"].set_visible(False)
    fig.tight_layout()
    fig.savefig(f"{outdir}/fig_shape.pdf", dpi=300)
    fig.savefig(f"{outdir}/fig_shape.png", dpi=170)
    print("wrote", f"{outdir}/fig_shape.pdf")


if __name__ == "__main__":
    main()
