# Anatomy of a Formal Proof of the Generalized Riemann Hypothesis

**Prof. Massimo Gaspari**<br>
Department of Physics, Informatics and Mathematics, University of Modena and Reggio Emilia, Italy<br>
[massimo.gaspari@unimore.it](mailto:massimo.gaspari@unimore.it) · ORCID [0000-0003-2754-9258](https://orcid.org/0000-0003-2754-9258)

## [Read the paper (PDF, 19 pages)](Anatomy_of_a_Formal_Proof_of_GRH.pdf)

This repository holds the paper, its Lean certificate and the scripts behind its measurements:
[paper](Anatomy_of_a_Formal_Proof_of_GRH.pdf) · [certificate](lean/) · [data](data/) · [scripts](scripts/)

## Abstract

The Riemann Hypothesis, with its generalization to Dirichlet L-functions, now has a proof that a computer has
checked: in its compact edition, 84,000 lines of Lean. Written accounts of it have followed, of sixty to seven
hundred pages. We ask a different question: what is the shape of the formal proof, and how little of it must a
mathematician read to hold the whole argument? We answer with measurements.

*The whole proof passes through one narrow waist*: a one-sided bound for a weighted sum over primes, which takes
36 lines of definitions to state and carries 99.6% of the proof.
*Above the waist, everything fits in a few pages*, and we give it, relative to a short list of stated lemmas of
the library: the hypothesis follows from the prime bound by a criterion of Landau type, and the prime bound follows
from three deep theorems through a single inequality between nine real numbers, the *squeeze*.
*Below the waist there is no shortcut*: in a greedy search, citing the 30 most useful background lemmas hides only
12% of the proof. But the proof is long because it is wide, not because it is deep: every one of its 12,385
declarations lies within 18 steps of the final theorem, and no chain of reasoning in it is longer than 1,780 lines.

We also trace where the exponent ½ comes from: it is the balance between the number of theta lifts and the price
of the level. The deep step has a miniature: played with one integer polynomial on [0, 1] in place of a family of
automorphic forms, the same squeeze is Nair's proof of Chebyshev's lower bound, checked here over Mathlib alone.
A certificate file makes the Lean kernel confirm our two deductions and the statement of every theorem we quote.

<p align="center">
  <a href="Anatomy_of_a_Formal_Proof_of_GRH.pdf"><img src="paper/figure1.png" width="760" alt="The proof at a glance: the readable chain, the three deep theorems, the proof by field and to scale"></a>
</p>
<p align="center"><em>Figure 1 of the paper (click it to open the PDF). Arrows mean "implies". In part 2, bars that lie above each other depend on the same lines of the proof.</em></p>

## What this is, and is not

- The paper contains no new mathematics, and it does not explain the three deep theorems of the proof; it measures
  the formal proof and writes out only the top of the argument.
- Machine checking shows that the formal statements follow from the axioms. Acceptance of the proof by the
  mathematical community is a separate matter, which this work does not address. The repository of the Lean proof
  studied here itself says that no mathematician has read it through.
- The author has not refereed the mathematics below the one-sided prime bound.

## The proof studied

The measurements are for the shorter Lean 4 proof by L. Sernau et al.,
[lsernau/grh-lean](https://github.com/lsernau/grh-lean), compact edition, commit `72fead1` (Lean 4.35.0), a
rearrangement of the proof released by L. Alpöge on 20 November 2026. This repository does not contain that proof:
it contains what was measured on it and a certificate that ties the paper to it. For the mathematics itself, read
M. O. Rubinstein's outline and B. Liu's written proof (references [18] and [7] of the paper).

## What is here

| Path | Contents |
|---|---|
| `Anatomy_of_a_Formal_Proof_of_GRH.pdf` | the paper |
| `paper/` | its LaTeX source and figures (built with `tectonic paper.tex`; plain ASCII LaTeX, not tested with pdflatex) |
| `lean/` | the certificate (`Squeeze.lean`, `Certificate.lean`, `Toy.lean`; Section 11 of the paper), its 16 controls and checksums, and the extractor of the dependency graph |
| `data/` | the dependency graph of the compact edition (51,804 constants, gzip), and the small tables behind the figures |
| `scripts/` | the Python scripts behind the numbers and figures of Sections 3, 4 and 10 |

## Reproduce the measurements

Python 3 with `numpy` and `matplotlib` (`mpmath` for the last script). From the repository root:

```bash
gunzip -k data/grh_compact_depgraph.tsv.gz
python scripts/waypoints.py            # reading base and proof weight of every theorem; run this first
python scripts/paper_numbers.py        # the tables of Sections 3 and 8, and the count of Section 12
python scripts/overlap.py              # how Theorems A, B, C share their dependencies; composition by area
python scripts/game_depth.py           # longest chains
python scripts/shape_figures.py        # Figure 2 and data/shape_profile.tsv
python scripts/make_glance_tikz.py     # Figure 1 (paper/fig_glance.tex)
python scripts/heavy_tree.py           # the list of Section 10 (paper/zoom.tex) and data/zoom_map.txt
python scripts/waists.py               # citation test, 30 steps of a full greedy search; about half an hour
python scripts/remainder_numerics.py   # Figure 3 (d = 7, M = 1); about eight minutes
```

The dependency graph itself was produced by elaborating `lean/DepGraph.lean` inside the compact edition; it prints
one line per constant.

Not reproduced by these scripts: the verification runs of Section 2 and the share of unused code quoted in
Section 3 (0.13%), which need the Lean builds themselves.

## Check the certificate

Build the compact edition of grh-lean at commit `72fead1`, copy the three Lean files into a new folder
`anatomy/` inside `grh-compact`, and run there:

```bash
OPT="-DautoImplicit=false -DrelaxedAutoImplicit=false"
lake env bash -c "LEAN_PATH=\$LEAN_PATH:anatomy lean $OPT -o anatomy/Squeeze.olean anatomy/Squeeze.lean"
lake env bash -c "LEAN_PATH=\$LEAN_PATH:anatomy lean $OPT anatomy/Certificate.lean"
lake env bash -c "LEAN_PATH=\$LEAN_PATH:anatomy lean $OPT anatomy/Toy.lean"
```

Each should end without error and report only the axioms `propext`, `Classical.choice` and `Quot.sound`.
`lean/CONTROLS.txt` lists 16 one-symbol alterations that Lean refuses.

## Licence, credit and citation

The mathematics is Alpöge's, in the shorter arrangement of Sernau et al. The code in this repository is under the
Apache License 2.0 (see `LICENSE` and `NOTICE`); the paper is under CC BY 4.0. To cite this work, use the
"Cite this repository" button on GitHub (`CITATION.cff`).

AI tools assisted in the preparation of this work. The author is responsible for its content.
