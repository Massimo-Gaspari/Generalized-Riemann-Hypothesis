#!/usr/bin/env python3
"""How the three deep theorems A, B, C of the compact GRH proof share their dependencies, and what the proof is
made of by area. Input: data/grh_compact_depgraph.tsv (from DepGraph.lean). Lines = hand-written declaration lines.
usage: overlap.py [depgraph.tsv]"""
import sys
import collections
sys.path.insert(0, "scripts")
from waypoints import load, user, lines, closure, all_edges


def main():
    C = load(sys.argv[1] if len(sys.argv) > 1 else "data/grh_compact_depgraph.tsv")
    bn = {c["name"]: c["id"] for c in C}

    def under(name):
        return {i for i in closure(C, [bn[name]], all_edges) if user(C[i])}

    def w(s):
        return sum(lines(C[i]) for i in s)

    G = under("New.grh")
    A, B, Cc = under("Data.short_forms"), under("Data.enough_forms"), under("Data.integral_forms_long")
    tot = w(G)
    print(f"GRH {tot}  A {w(A)}  B {w(B)}  C {w(Cc)}  union {w(A | B | Cc)}  outside A,B,C {w(G - (A | B | Cc))}")
    regions = [("in all three", A & B & Cc), ("A and B only", (A & B) - Cc), ("A and C only", (A & Cc) - B),
               ("B and C only", (B & Cc) - A), ("A only", A - B - Cc), ("B only", B - A - Cc), ("C only", Cc - A - B)]
    for name, s in regions:
        print(f"  {name:14s} {w(s):6d} lines  {100 * w(s) / tot:5.1f}%")
    # composition by area (second component of the module name), and how many of A, B, C use each area
    area = collections.defaultdict(set)
    for i in G:
        m = C[i]["mod"].split(".")
        area[".".join(m[:2]) if m[0] == "Lib" else m[0] + "." + m[1] if len(m) > 1 else m[0]].add(i)
    print("\narea  lines  share  used by A / B / C (lines)")
    for a, s in sorted(area.items(), key=lambda kv: -w(kv[1])):
        print(f"  {a:28s} {w(s):6d} {100 * w(s) / tot:5.1f}%   {w(s & A):6d} {w(s & B):6d} {w(s & Cc):6d}")
    lib = {i for i in G if C[i]["mod"].startswith("Lib")}
    print(f"\nLib {w(lib)} ({100 * w(lib) / tot:.1f}%)  New+other {w(G - lib)}")
    # reuse: number of the three theorems each line serves
    # in-degree: how many declarations use each declaration directly
    indeg = collections.Counter()
    for i in G:
        for d in set(all_edges(C[i])):
            if d in G:
                indeg[d] += 1
    used_once = [i for i in G if indeg[i] <= 1]
    print(f"declarations used directly by at most one other: {len(used_once)} of {len(G)} "
          f"({100 * len(used_once) / len(G):.1f}%), {w(used_once)} lines")
    hubs = sorted(G, key=lambda i: -indeg[i])[:8]
    print("most used:", [(C[i]["name"], indeg[i]) for i in hubs])


if __name__ == "__main__":
    main()
