#!/usr/bin/env python3
"""Numbers of the paper that the other scripts do not print: the reading-base table and the waist table of
Section 3, the table of Section 8, and the count of Section 12 (lines under none of the eleven stated inputs).
Input: data/grh_compact_depgraph.tsv and data/grh_compact_waypoints.pkl (written by waypoints.py)."""
import collections
import pickle
import sys

sys.path.insert(0, "scripts")
from waypoints import load, user, lines, closure, all_edges, stmt_edges  # noqa: E402

TABLE = ["New.grh", "eventually_primeError_le_rpow", "entireL_ne_zero_of_primeError_le", "star_inequality",
         "Data.short_forms", "Data.enough_forms", "Data.integral_forms_long"]
INPUTS = ["Data.short_forms", "Data.enough_forms", "Data.integral_forms_long", "isPolar_primeError", "IsPolar.landau",
          "exists_entireL_quadTwist_ne_zero", "exists_data", "Data.remainder_eq", "IsPolar.exists_window_sub_mul_le",
          "Data.abs_mainHeight_add_remainder_le", "Data.finrank_rows_ne_zero"]


def main():
    C = load("data/grh_compact_depgraph.tsv")
    bn = {c["name"]: c["id"] for c in C}
    rows = pickle.load(open("data/grh_compact_waypoints.pkl", "rb"))  # (ndefs, def lines, weight, name, module)

    def w(s):
        return sum(lines(C[i]) for i in s)

    def under(name):
        return {i for i in closure(C, [bn[name]], all_edges) if user(C[i])}

    def base(name):
        return {i for i in closure(C, C[bn[name]]["t"], stmt_edges)
                if user(C[i]) and C[i]["kind"] != "thm" and not C[i]["inst"]}

    print("Section 3, first table: reading base (definitions, lines) and proof weight")
    union = set()
    for n in TABLE:
        b = base(n); union |= b
        print(f"  {n:36s} {len(b):4d} {w(b):6d} {w(under(n)):7d}")
    print(f"  {'all of the above together':36s} {len(union):4d} {w(union):6d}")

    print("Section 3, waist table: limit, theorems, heaviest proof weights (GRH aside)")
    for lim in (25, 50, 100, 200, 400):
        sel = sorted((r for r in rows if r[1] <= lim and r[3] != "New.grh"), key=lambda r: -r[2])
        print(f"  {lim:4d} lines  {len(sel) + 1:5d}  " + ", ".join(f"{r[3]} {r[2]}" for r in sel[:2]))
    total = w(under("New.grh"))
    half = [r for r in rows if r[2] >= total / 2]
    print(f"  theorems carrying at least half of the proof: {len(half)}")
    zero = [r for r in rows if r[0] == 0]
    print(f"  statements over Mathlib alone: {len(zero)}, heaviest {max(r[2] for r in zero)} lines")

    print("Section 8: declarations under each theorem by area (Lib.General aside), five largest")
    for n in TABLE[4:]:
        cnt = collections.Counter(".".join(C[i]["mod"].split(".")[:2]) for i in under(n))
        cnt.pop("Lib.General", None)
        print(f"  {n:28s} " + ", ".join(f"{a} {k}" for a, k in cnt.most_common(5)))

    rest = under("New.grh")
    for n in INPUTS:
        rest -= under(n)
    print(f"Section 12: lines under none of the eleven stated inputs: {w(rest)}, in {len(rest)} declarations")
    for i in sorted(rest, key=lambda i: -lines(C[i])):
        print(f"  {lines(C[i]):3d}  {C[i]['name']}")


if __name__ == "__main__":
    main()
