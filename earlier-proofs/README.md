# Earlier proofs

Before the proofs in Paper A we had other, longer proofs for three, four and five rows. **The papers do not depend on these programs.** They
are kept as independent confirmation, and they are research code: short names, few comments. `python check.py earlier` runs most of them.
All are compiled with `g++ -O2 -std=c++17 -static`.

## Three rows

| Program | What it checks | Result |
|---|---|---|
| [`small_values.py`](three-rows/small_values.py) | T(n,3) for n ≤ 6 by brute force | 3, 4, 4, 5, 6, 8 |
| [`automaton.py`](three-rows/automaton.py) `3` | T(n,3) ≤ n + 2 with a transfer matrix that forbids only triangles spanning at most three columns | `sup excess = 2` |
| [`equality.cpp`](three-rows/equality.cpp) | the equality lemma of the old proof for odd n | overall maximum 2, maximum with a violated condition 1 |
| [`prefix.cpp`](three-rows/prefix.cpp) `150` | the prefix lemma of the old proof for odd n | `mismatches=0 tail-period-violations=0 impure-prefixes=0` |
| [`prefix_check.py`](three-rows/prefix_check.py) `26` | the same, independent | 8 or 7 prefixes for each length |

## Four rows

**T(n,4) ≤ n + 2, by an automaton**

| Program | What it checks | Result |
|---|---|---|
| [`auto4.cpp`](four-rows/auto4.cpp) `4 10 3` | a finite automaton that forbids triangles of extent at most 10 and those of type (β); `CERT=file` writes a certificate | `for n>=2: 2` |
| [`check_cert4.cpp`](four-rows/check_cert4.cpp) `file` | an independent checker of the certificate | `CERTIFICATE ACCEPTED` |

**T(n,4) ≤ n + 1 for odd n, by two automata that read the set at two speeds**

| Program | What it checks | Result |
|---|---|---|
| [`prefix4.cpp`](four-rows/prefix4.cpp) `41` | all admissible prefixes | 1162 prefixes of length 41 |
| [`auto4two.cpp`](four-rows/auto4two.cpp) `10 6` | the prefix lemma | `extends 6 more steps: 0` |
| [`auto4fin.cpp`](four-rows/auto4fin.cpp) `10 6` | no complete set with n + 2 points | `surviving all checks: 0` |
| [`check_two.cpp`](four-rows/check_two.cpp) `pre 10 file`, `fin 10 file` | an independent checker of both certificates | `CERTIFICATE ACCEPTED` |

**The same two bounds, from a minimal counterexample**

| Program | What it checks | Result |
|---|---|---|
| [`ladder5.cpp`](four-rows/ladder5.cpp) `30` | n + 2: all runs have length at most 5 | `complete ladders: 0` |
| [`ladfold.cpp`](four-rows/ladfold.cpp) `0 r L 12 12` | n + 2: the longest run is in row r = 0, 1 and has length L = 6, …, 12, or -1, -2 for all longer odd, even lengths | `can still fail=0` |
| [`oddlad5.cpp`](four-rows/oddlad5.cpp) `60` | odd n: all runs have length at most 5 | `counterexamples: 0` |
| [`oddfold.cpp`](four-rows/oddfold.cpp) `0 r L 12 12` | odd n: a longest run of length L = 6, …, 29, -1, -2 (up to 5 GB and 20 minutes; not in `check.py`) | `can still fail=0` |

**The 2n + 16 extremal sets for even n**

| Program | What it checks | Result |
|---|---|---|
| [`twoRun.cpp`](four-rows/twoRun.cpp) `14 60` | all sets with two runs and two end columns | 2n + 16 sets for every even n |
| [`attach.cpp`](four-rows/attach.cpp) `100` | an extremal block and an empty column cannot be completed | `complete sets found=0` |
| [`attsig.cpp`](four-rows/attsig.cpp) `100 1000` | longer blocks behave like the blocks used by `attach` | `new signatures: 0` |
| [`leftend.cpp`](four-rows/leftend.cpp) `61` | all left ends of an extremal set | 248 left ends of 32 types |
| [`singw.cpp`](four-rows/singw.cpp) `64 2` | words with one point per column are staircases, except near the ends | `longest word with non-staircase middle: 12` |
| [`indep4.cpp`](four-rows/indep4.cpp) `mode` | an independent program for all these checks; `mode` is `ladder`, `odd`, `tworun`, `attach`, `leftend`, `singw` or `exact` | the same counts |

## Five rows

T(n,5) ≤ n + 2 for n ≥ 205, by a search in which long runs have variable length. Together with the exact values for n ≤ 204 this was the first proof of
Theorem 17.

| Program | What it checks | Result |
|---|---|---|
| [`sym5.cpp`](five-rows/sym5.cpp) with `TGT=3 NMIN=205` in the environment | the search, about 16 minutes | `nodes=9768364 found=0` |
| [`indep5.cpp`](five-rows/indep5.cpp) | an independent program | `nodes=12668646 found=0` |
