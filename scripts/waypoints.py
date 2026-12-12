#!/usr/bin/env python3
"""Waypoint analysis of the verified compact GRH proof (input: data/grh_compact_depgraph.tsv, from DepGraph.lean).
For every user-written theorem: statement cost (project definitions a reader must know to read the statement,
followed through definition bodies) and proof weight (lines of all project declarations the proof rests on).
Also the Lib/New interface (background statements the new argument uses directly)."""
import sys, collections
from functools import lru_cache

def load(path):
    C = []
    for ln in open(path, encoding="utf-8"):
        f = ln.rstrip("\n").split("\t")
        C.append(dict(id=int(f[0]), name=f[1], kind=f[2], mod=f[3], l0=int(f[4]), l1=int(f[5]), internal=f[6] == "true",
                      struct=f[7] == "true", cls=f[8] == "true", inst=f[9] == "true", prop=f[10] == "true",
                      t=[int(x) for x in f[11].split()], v=[int(x) for x in f[12].split()]))
    C.sort(key=lambda c: c["id"])
    return C

def user(c):  # hand-written declaration
    return (not c["internal"]) and c["l0"] > 0 and c["kind"] in ("thm", "def", "ind")

def lines(c): return c["l1"] - c["l0"] + 1

def closure(C, roots, edges):
    seen = set(); todo = list(roots)
    while todo:
        n = todo.pop()
        if n in seen: continue
        seen.add(n)
        todo.extend(d for d in edges(C[n]) if d not in seen)
    return seen

def stmt_edges(c):
    # to READ something: a theorem needs only its statement; a definition needs its type and its body
    if c["kind"] == "thm" or (c["prop"] and c["kind"] != "ind"): return c["t"]
    return c["t"] + c["v"]

def all_edges(c): return c["t"] + c["v"]

def main():
    C = load(sys.argv[1] if len(sys.argv) > 1 else "data/grh_compact_depgraph.tsv")
    byname = {c["name"]: c["id"] for c in C}
    U = [c for c in C if user(c)]
    print(f"constants {len(C)}  hand-written {len(U)}  thm {sum(c['kind']=='thm' for c in U)}  def/ind {sum(c['kind']!='thm' for c in U)}")
    root = byname["New.grh"]
    spine = closure(C, [root], all_edges)
    S = [c for c in U if c["id"] in spine]
    print(f"needed by New.grh: {len(S)} hand-written decls, {sum(lines(c) for c in S)} decl lines")
    # reading cost of the definitions (what must be read to understand statements)
    defs = [c for c in S if c["kind"] != "thm" and not c["prop"]]
    print(f"  of which definitions (non-Prop def/ind): {len(defs)}, {sum(lines(c) for c in defs)} lines; instances {sum(c['inst'] for c in defs)}")
    rows = []
    for c in S:
        if c["kind"] != "thm": continue
        sc = closure(C, c["t"], stmt_edges)
        sd = [C[i] for i in sc if user(C[i]) and C[i]["kind"] != "thm" and not C[i]["inst"]]
        pc = closure(C, [c["id"]], all_edges)
        pw = sum(lines(C[i]) for i in pc if user(C[i]))
        rows.append((len(sd), sum(lines(x) for x in sd), pw, c["name"], c["mod"]))
    import pickle; pickle.dump(rows, open("data/grh_compact_waypoints.pkl", "wb"))
    z = [r for r in rows if r[0] == 0]
    print(f"theorems needed by GRH: {len(rows)};  statable with Mathlib only (0 project definitions): {len(z)}")
    for thr in (1000, 5000, 20000, 40000):
        print(f"  Mathlib-only statements with proof weight >= {thr} lines: {sum(r[2] >= thr for r in z)}")
    print("\nTOP Mathlib-only statements by proof weight")
    for r in sorted(z, key=lambda r: -r[2])[:40]: print(f"  {r[2]:6d}  {r[3]}  [{r[4]}]")
    print("\nSPINE theorems: statement cost (defs, lines) and proof weight")
    for nm in ["New.grh", "eventually_primeError_le_rpow", "entireL_ne_zero_of_primeError_le", "IsPolar.exists_window_sub_mul_le",
               "star_inequality", "exists_data", "Data.short_forms", "Data.enough_forms", "Data.integral_forms_long",
               "Data.exists_family_covolumeSq_le", "Data.heightPerRow_le", "Data.remainder_eq", "exists_isFitFamily",
               "Data.crude_rows", "one_determinant", "Data.volume_iota_eq_prod_liftVolume"]:
        for r in rows:
            if r[3] == nm: print(f"  {r[0]:5d} defs {r[1]:6d} lines | proof {r[2]:6d} lines | {nm}")
    # Lib / New interface
    isnew = lambda c: c["mod"].startswith("New") or c["mod"] in ("Main",)
    newset = [c for c in S if isnew(c)]
    def lib_frontier(c, seen):
        out = set(); todo = list(all_edges(c))
        while todo:
            n = todo.pop()
            if n in seen: continue
            seen.add(n); d = C[n]
            if isnew(d): continue
            if user(d): out.add(n)
            else: todo.extend(all_edges(d))  # auxiliary constant: look through it
        return out
    seen = set(); F = set()
    for c in newset: F |= lib_frontier(c, seen)
    Ft = [C[i] for i in F if C[i]["kind"] == "thm"]; Fd = [C[i] for i in F if C[i]["kind"] != "thm"]
    zn = {r[3] for r in z}
    print(f"\nINTERFACE New -> Lib: New part {len(newset)} decls, {sum(lines(c) for c in newset)} decl lines")
    print(f"  Lib declarations used directly by New: {len(F)}  (theorems {len(Ft)}, definitions {len(Fd)})")
    print(f"  of the interface theorems, Mathlib-only statements: {sum(c['name'] in zn for c in Ft)}")
    top = collections.Counter(".".join(c["mod"].split(".")[:2]) for c in Ft)
    print("  interface theorems by Lib folder:", top.most_common(30))

if __name__ == "__main__":
    main()
