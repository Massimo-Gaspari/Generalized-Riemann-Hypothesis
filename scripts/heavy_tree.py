#!/usr/bin/env python3
"""Zoom map of the verified compact GRH proof: starting from New.grh, list for each theorem the theorems its own
proof uses directly that carry at least THR lines (heavy inputs), recursively. Each node: lines of its own
declaration, proof weight, reading base (lines of definitions needed to read the statement).
Input: data/grh_compact_depgraph.tsv and the table written by waypoints.py.
One run writes both files of the paper: the full map (to DEPTH levels) and the short list of Section 10 (TEXDEPTH).
usage: heavy_tree.py [THR=30000] [DEPTH=7] [TEXDEPTH=4]"""
import sys, pickle
sys.path.insert(0, "scripts")
from waypoints import load, user, lines

def main():
    thr = int(sys.argv[1]) if len(sys.argv) > 1 else 30000
    depth = int(sys.argv[2]) if len(sys.argv) > 2 else 7
    texdepth = int(sys.argv[3]) if len(sys.argv) > 3 else 4
    C = load("data/grh_compact_depgraph.tsv"); bn = {c["name"]: c["id"] for c in C}
    rows = pickle.load(open("data/grh_compact_waypoints.pkl", "rb"))
    info = {bn[r[3]]: r for r in rows}  # (ndefs, deflines, weight, name, mod)
    def direct(n):  # user theorems used directly by the proof of n (looking through auxiliary constants)
        out = set(); seen = set(); todo = list(C[n]["v"])
        while todo:
            k = todo.pop()
            if k in seen: continue
            seen.add(k); c = C[k]
            if user(c):
                if c["kind"] == "thm": out.add(k)
            else: todo.extend(c["t"] + c["v"])
        return out
    def tree(maxlvl):
        shown = set(); acc = []
        def walk(n, lvl):
            kids = sorted((k for k in direct(n) if k in info and info[k][2] >= thr), key=lambda k: -info[k][2])
            rep = n in shown
            acc.append((lvl, n, rep))
            if rep or lvl >= maxlvl: return
            shown.add(n)
            for k in kids: walk(k, lvl + 1)
        walk(bn["New.grh"], 0)
        return acc
    full, short = tree(depth), tree(texdepth)
    print(f"# full map: {len(full)} rows, {len({n for _, n, _ in full})} distinct theorems, threshold {thr}, depth {depth}; "
          f"short list: {len(short)} rows, depth {texdepth}")
    # outputs for the paper: the short list as LaTeX (ASCII names only) and the full map as text
    import re, os
    os.makedirs("data", exist_ok=True)
    with open("paper/zoom.tex", "w") as f, open("data/zoom_map.txt", "w", encoding="utf-8") as g:
        g.write(f"Zoom map: theorems whose proof weight is >= {thr} lines, by direct use, from New.grh.\n"
                "own = lines of the theorem's own declaration; weight = lines of everything it rests on; read = lines of\n"
                "project definitions needed to read its statement.\n\n")
        for lvl, n, rep in short:
            r = info[n]; assert r[3].isascii(), r[3]
            f.write(f"\\noindent\\hspace*{{{lvl*0.9:.1f}em}}\\lean{{{r[3]}}}" +
                    (" \\emph{(above)}" if rep else f"\\hfill {lines(C[n])} / {r[2]:,} / {r[1]:,}".replace(",", "{,}")) + "\\par\n")
        for lvl, n, rep in full:
            r = info[n]
            g.write(f"{'  '*lvl}{r[3]}  [own {lines(C[n])} | weight {r[2]} | read {r[1]}]  {r[4]}" + ("  (above)\n" if rep else "\n"))

if __name__ == "__main__":
    main()
