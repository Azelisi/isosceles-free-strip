# Isosceles-free subsets of grids

[![Checks](https://github.com/Azelisi/isosceles-free-strip/actions/workflows/checks.yml/badge.svg)](https://github.com/Azelisi/isosceles-free-strip/actions/workflows/checks.yml)
[![Lean proofs](https://github.com/Azelisi/isosceles-free-strip/actions/workflows/lean.yml/badge.svg)](https://github.com/Azelisi/isosceles-free-strip/actions/workflows/lean.yml)

How many points of a grid with n columns and k rows can be chosen so that no three of them form an isosceles triangle of positive
area? The maximum is called T(n,k) ([OEIS A271914](https://oeis.org/A271914)). One full row gives n points, and for a long grid the best
sets are only slightly larger. This set shows T(12,3) ≥ 14:

```
X..........X
X..........X
.XXXXXXXXXX.
```

This repository contains the Lean 4 proofs and the programs for two papers by Egor Markin:

* **Paper A**: *Isosceles-free subsets of grids with few rows* ([doi:10.5281/zenodo.25550404](https://doi.org/10.5281/zenodo.25550404))
* **Paper B**: *Isosceles-free subsets of long grids: bounded excess and eventual periodicity* ([doi:10.5281/zenodo.25551165](https://doi.org/10.5281/zenodo.25551165))

## Results

| Rows | T(n,k) for large n | Smaller n | Proof |
|---|---|---|---|
| 1 | n | n for all n | Lean |
| 2 | n, for n ≥ 4 | 2, 2, 4 for n = 1, 2, 3 | Lean |
| 3 | n + 2 for even n, n + 1 for odd n, for n ≥ 5 (Wu's conjecture) | 3, 4, 4, 5 for n = 1, 2, 3, 4 | Lean |
| 4 | n + 2 for even n, n + 1 for odd n, for n ≥ 14 | every n is known | Lean |
| 5 | n + 2, for n ≥ 22 | every n is known | Lean |
| 6 | n + 3, for n ≥ 35 | every n is known | **programs, not Lean** |
| any k | at most n + C(k); the difference T(n,k) − n is eventually periodic in n and computable | – | Lean |

Three rows were first proved by others: [blakestone-x](https://github.com/blakestone-x/math) (10 December 2026) and
[juice-jpg](https://github.com/juice-jpg/OEIS-A271914-H3-Proof) (Lean, 14 December 2026).

The few values for n ≤ 3 in two rows and n ≤ 4 in three rows are immediate; [`exact_values.cpp`](programs/exact_values.cpp) prints them.

## Where to look

| | |
|---|---|
| [`lean/IsoStrip/MainResults.lean`](lean/IsoStrip/MainResults.lean) | **start here**: the main theorems, stated in Lean with few definitions |
| [`docs/paper-A.md`](docs/paper-A.md), [`docs/paper-B.md`](docs/paper-B.md) | every numbered statement of the papers, with the Lean theorem or the program that verifies it |
| [`docs/programs.md`](docs/programs.md) | what each program does, how to run it, what it should print |
| [`lean/`](lean/README.md) | the Lean project, with a guide to its files |
| [`programs/`](programs) | the programs used by the papers |
| [`earlier-proofs/`](earlier-proofs/README.md) | programs of older proofs that the papers no longer need |

## How to check it

**The Lean proofs.** Install [Lean](https://lean-lang.org/install/), then

```
cd lean
lake exe cache get
lake build
lake env lean Axioms.lean
```

The last command prints the axioms behind every theorem named in `docs/`; only `propext`, `Classical.choice` and `Quot.sound` occur.
The build needs a lot of memory; see [`lean/README.md`](lean/README.md) for smaller machines.

**The programs.** With Python 3.8 or newer and g++, and no other packages:

```
python check.py          # a few minutes
python check.py full     # the sizes used in the papers, several hours
```

[`check.py`](check.py) compiles and runs the programs and compares the results with the numbers in the papers. It also checks that the tables in
`docs/` agree with the Lean files. GitHub Actions runs `python check.py` after every change, and the Lean build after every change in `lean/`.

## Acknowledgement

The proofs and the code were developed with the assistance of an AI system (Claude, Anthropic).

## License

MIT, see [`LICENSE`](LICENSE).
