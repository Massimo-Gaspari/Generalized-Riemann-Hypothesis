#!/usr/bin/env python3
"""The challenge game on the verified compact GRH proof (input: data/grh_compact_depgraph.tsv).
A play: start at New.grh; the Prover shows the current declaration (its lines); the Skeptic picks ONE hand-written
declaration it uses directly (statement or proof/body, looking through auto-generated constants) and doubts it;
repeat until a declaration that uses only Mathlib. Measured: cost of a play = lines shown.
  worst    longest play by lines (Skeptic maximises)      steps  longest play by number of moves
  random   expected lines if the Skeptic picks uniformly
Two boards: 'all' (theorems and definitions may be doubted) and 'thm' (only theorems; proof edges only).
usage: game_depth.py [depgraph.tsv]"""
import sys
sys.path.insert(0, "scripts")
from waypoints import load, user, lines

def kids_fn(C, mode):
    cache = {}
    def kids(n):
        if n in cache: return cache[n]
        c = C[n]; out = set(); seen = set()
        todo = list(c["v"]) if mode == "thm" else list(c["t"] + c["v"])
        while todo:
            k = todo.pop()
            if k in seen or k == n: continue
            seen.add(k); d = C[k]
            if user(d):
                if mode == "all" or d["kind"] == "thm": out.add(k)
                elif mode == "thm": pass  # a definition is read, not doubted; do not look inside it
            else: todo.extend(d["t"] + d["v"])
        cache[n] = sorted(out); return cache[n]
    return kids

def analyse(C, root, mode):
    kids = kids_fn(C, mode)
    order = []; state = {}; stack = [(root, 0)]
    while stack:  # iterative post-order; the graph is acyclic (kernel order)
        n, i = stack.pop()
        if i == 0:
            if n in state: continue
            state[n] = 1
        ks = kids(n)
        if i < len(ks):
            stack.append((n, i + 1))
            if ks[i] not in state: stack.append((ks[i], 0))
            else: assert state[ks[i]] == 2, "cycle"
        else: state[n] = 2; order.append(n)
    worst = {}; steps = {}; rnd = {}; nxt = {}
    for n in order:
        ks = kids(n); own = lines(C[n])
        if ks:
            b = max(ks, key=lambda k: worst[k]); nxt[n] = b
            worst[n] = own + worst[b]; steps[n] = 1 + max(steps[k] for k in ks)
            rnd[n] = own + sum(rnd[k] for k in ks) / len(ks)
        else: worst[n] = own; steps[n] = 1; rnd[n] = own
    path = [root]
    while path[-1] in nxt: path.append(nxt[path[-1]])
    total = sum(lines(C[n]) for n in order)
    return dict(n=len(order), total=total, worst=worst[root], steps=steps[root], rnd=rnd[root], path=path,
                maxown=max(lines(C[n]) for n in order))

def main():
    C = load(sys.argv[1] if len(sys.argv) > 1 else "data/grh_compact_depgraph.tsv")
    root = {c["name"]: c["id"] for c in C}["New.grh"]
    for mode in ("all", "thm"):
        r = analyse(C, root, mode)
        print(f"board={mode}\tdeclarations={r['n']}\tlines={r['total']}\tworst_play_lines={r['worst']}"
              f"\tworst_play_moves={len(r['path'])}\tmax_moves={r['steps']}\trandom_play_lines={r['rnd']:.1f}"
              f"\tlongest_single_declaration={r['maxown']}\tworst/total={100 * r['worst'] / r['total']:.2f}%")
        if "-v" in sys.argv:
            for n in r["path"]: print(f"   {lines(C[n]):4d}  {C[n]['kind']}  {C[n]['name']}")

if __name__ == "__main__":
    main()
