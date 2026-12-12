#!/usr/bin/env python3
"""Greedy 'citation cut' of the verified compact GRH proof: pick k background (Lib) theorems to treat as cited
results (statement kept, proof hidden; the kernel still checks them) so that the proof a reader must follow is as
small as possible. Input: data/grh_compact_depgraph.tsv + data/grh_compact_waypoints.pkl (from waypoints.py).

A declaration is 'followed' if GRH reaches it through uses that do not pass through the proof of a cited theorem.
Cost of a set K of citations = lines of followed hand-written declarations outside K, plus lines of definitions that
are needed only to read the statements of cited theorems. Full greedy: at every step every candidate is evaluated
again (a lazy greedy is not valid here: the gain of a citation can grow after others have been made).
usage: waists.py [K=30] [max statement lines=400]"""
import pickle
import sys
import time

sys.path.insert(0, "scripts")
from waypoints import load, user, lines  # noqa: E402


def main():
    kmax = int(sys.argv[1]) if len(sys.argv) > 1 else 30
    cap = int(sys.argv[2]) if len(sys.argv) > 2 else 400
    C = load("data/grh_compact_depgraph.tsv")
    byname = {c["name"]: c["id"] for c in C}
    rows = pickle.load(open("data/grh_compact_waypoints.pkl", "rb"))  # (ndefs, def lines, weight, name, module)
    N = len(C)
    root = byname["New.grh"]
    full = [tuple(set(c["t"] + c["v"])) for c in C]                      # needed to follow the proof or body
    stmt = [tuple(set(c["t"] if (c["kind"] == "thm" or (c["prop"] and c["kind"] != "ind")) else c["t"] + c["v"]))
            for c in C]                                                   # needed to read the statement only
    w = [lines(c) if user(c) else 0 for c in C]
    wdef = [lines(c) if (user(c) and c["kind"] != "thm") else 0 for c in C]

    def cost(K):
        """(lines followed, lines of statement-only definitions) when the theorems in K are cited."""
        seen = bytearray(N); seen[root] = 1; todo = [root]; p = 0
        while todo:
            n = todo.pop()
            if n in K:
                continue
            p += w[n]
            for d in full[n]:
                if not seen[d]:
                    seen[d] = 1; todo.append(d)
        s1 = bytearray(N); todo = [d for c in K if seen[c] for d in stmt[c] if not seen[d]]
        d1 = 0
        while todo:
            n = todo.pop()
            if s1[n] or (seen[n] and n not in K):
                continue
            s1[n] = 1; d1 += wdef[n]
            todo.extend(d for d in stmt[n] if not s1[d])
        return p, d1

    cand = [byname[r[3]] for r in rows if r[4].startswith("Lib") and r[1] <= cap and r[2] >= 400]
    info = {byname[r[3]]: r for r in rows}
    K = set(); p0, d0 = cost(K); cur = p0 + d0; t0 = time.time(); picks = []
    print(f"candidates {len(cand)} (Lib theorems, statement <= {cap} lines of definitions, proof weight >= 400)")
    print(f"k=0  to follow: {p0} lines")
    for k in range(1, kmax + 1):
        best = None
        for c in cand:
            if c in K:
                continue
            p, d = cost(K | {c})
            if best is None or p + d < best[0]:
                best = (p + d, c, p, d)
        tot, c, p, d = best
        if tot >= cur:
            break
        K.add(c); cur = tot; picks.append(C[c]["name"])
        own = sum(w[i] for i in K)
        print(f"k={k:2d} followed {p:6d} + statement-only defs {d:3d} | hidden {p0 - p:5d} lines ({100 * (p0 - p) / p0:.2f}%), "
              f"of which the cited declarations themselves {own:5d} | cite {C[c]['name']} [{info[c][4]}] "
              f"t={time.time() - t0:.0f}s", flush=True)
    pickle.dump(picks, open(f"data/grh_compact_waists_cap{cap}.pkl", "wb"))


if __name__ == "__main__":
    main()
