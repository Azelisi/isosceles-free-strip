# Isosceles-free subsets of grids with few rows

[![Lean proofs](https://github.com/Azelisi/isosceles-free-strip/actions/workflows/lean.yml/badge.svg)](https://github.com/Azelisi/isosceles-free-strip/actions/workflows/lean.yml)

Code accompanying the note *Isosceles-free subsets of grids with few rows* by Egor Markin.

Let T(n,k) be the largest number of points of the n × k integer grid such that no three of them form an isosceles triangle of positive area ([OEIS A271914](https://oeis.org/A271914)). The note proves Wu's conjecture:

> for n ≥ 5, T(n,3) = n + 2 if n is even and T(n,3) = n + 1 if n is odd.

The note also determines T(n,4): for n ≥ 14 it is n+2 for even n and n+1 for odd n. The bound T(n,4) ≤ n+2 (Wu's Conjecture 1 for four rows) is `auto4.cpp`; the odd case is `auto4two.cpp` + `auto4fin.cpp` (`auto4pre.cpp` is the one-speed version, which is not sufficient).

For even n ≥ 14 the note also lists all extremal 4-row sets: exactly 2n+16 of them, in six families F1–F6 (`stripev.cpp` for n ≤ 256, then an induction using `attach.cpp`, `attsig.cpp`, `leftend.cpp`, `singw.cpp` and the two-run lemma, `twoRun.cpp`).

Five rows: T(n,5) is determined for every n, and T(n,5) = n+2 for all n ≥ 22. The whole theorem is formally verified (`IsoStrip.Five.T5_eq`, lean/IsoStrip/Five/): a short structural proof for n ≥ 52 and one exhaustive search for n ≤ 51. Independent checks: `stripev2 5 204` for n ≤ 204 (about 3 min for the last value) and, for n ≥ 205, the symbolic search `sym5.cpp` with its second implementation `indep5.cpp`.

Any number of rows: T(n,k) − n is bounded for every fixed k (Roth's theorem + Plünnecke–Ruzsa + Ruzsa's modelling argument); formally verified in Lean (lean/IsoStrip/AddComb.lean, lean/IsoStrip/Bounded.lean).

The excess grows with the number of rows: the largest excess for arbitrarily large n is at least (1/2 − o(1))·k/log k. Lean verifies the construction and T(n,k) ≥ n + k/(200 log k) for all large k and all n ≥ 1 (`IsoStrip.Growth.growth_rate`, lean/IsoStrip/Growth.lean, lean/IsoStrip/GrowthRate.lean).

The excess is eventually periodic: for every k there are n₀ and p with T(n+p,k) = T(n,k) + p for all n ≥ n₀. T(n,k) is a primitive recursive function of (n,k), and n₀, p and the largest excess that occurs for arbitrarily large n are primitive recursive functions of k. The same periodicity holds for every Presburger definable family of forbidden configurations that contains all triangles with a horizontal base and apex above or below its midpoint, if some row contains no member of the family; for example for isosceles triangles in grids with rectangular cells. The values, a threshold, a period and the limiting excess are then computed by primitive recursive functions from the formula that defines the family. All of this is verified in Lean (`IsoStrip.Periodic`, `IsoStrip.Effective`, `IsoStrip.Formula`), as are T(n,7) ≥ n+4 for even n ≥ 18 and T(n,9) ≥ n+5 for even n ≥ 32 (`IsoStrip.Examples`). The bound T(n,k) ≤ n + exp(C (log k)^9) is verified under the hypothesis of the Kelley–Meka / Bloom–Sisask bound for Roth's theorem, which is not in Mathlib (`IsoStrip.Upper.upper`).

Lean also verifies Wu's conjecture for three rows completely: T(n,3) ≤ n+2 for all n, T(n,3) = n+2 for even n ≥ 6 and T(n,3) = n+1 for odd n ≥ 5 (lean/IsoStrip/ThreeRows.lean, ThreeLower.lean, ThreeOdd.lean; kernel-checked certificates, standard axioms only). It also verifies T(n,2) = n for n ≥ 4 (TwoRows.lean), the list of extremal three-row sets for even n ≥ 8 (ThreeExtremal.lean), and, for four rows, T(n,4) ≤ n+2 for n ≥ 2 with equality for even n ≥ 6, T(n,4) = n+1 for odd n ≥ 15, the values for all smaller n (`T4_eq`), and the complete list of the 2n+16 extremal four-row sets for even n ≥ 14 (`extremal`, `extremal_card`) (lean/IsoStrip/Four/), and T(n,5) for every n ≥ 1 (lean/IsoStrip/Five/).

Wu's Conjecture 1 (T(n,k) ≤ n+k−2 for even n and k ≥ 2n) is false for n = 6: T(6,12) = 17 and T(6,17) = 22 exceed k+4. These values are already in the b-file of A271914; `check_six.py` verifies the two witnesses. These are the only exceptions with k ≥ 12.

Six rows: T(n,6) = n+3 for all n ≥ 35. The proof is computer-assisted and not formalized in Lean: exact values for n ≤ 75 (`strip 6 75`), and for n ≥ 76 a search over the two ends of the set and the transitions between long runs (directory `six`).

Two proofs of Wu's three-row conjecture were public before this repository: https://github.com/blakestone-x/math (A271914, 10 December 2026, also with the extremal sets for even n) and https://github.com/juice-jpg/OEIS-A271914-H3-Proof (Lean, 14 December 2026). In our proof the bound T(n,3) ≤ n + 2 is a finite potential argument. The odd case shows that the first L columns of a set with n + 2 points follow one of finitely many patterns (a double column, a run in one row and a tail of at most three columns) and that no pattern of odd length can be completed; these finite checks are run by the Lean kernel (`lean/IsoStrip/ThreeOdd.lean`, data from `lean/gen_odd.cpp`). The whole theorem is formally verified (`IsoStrip.Three.wu`). An earlier proof of the odd case (an induction on n with an equality lemma, a prefix lemma and base cases n ≤ 25) is kept as an independent check: `equality.cpp`, `prefix.cpp`, `strip.cpp`.

## Files

| File | What it checks | Command | Expected result |
|---|---|---|---|
| `strip.cpp` | Exact values T(n,k) by branch and bound with a "Russian doll" bound | `g++ -O2 -o strip strip.cpp && ./strip 3 61` | `T = n+2` (even n), `n+1` (odd n) for 5 ≤ n ≤ 61 |
| `small_values.py` | T(k,3) for k ≤ 6 by brute force over all subsets | `python small_values.py` | 3, 4, 4, 5, 6, 8 |
| `automaton.py` | Independent check of T(n,3) ≤ n + 2: a transfer matrix that forbids only triangles spanning at most 3 columns | `python automaton.py 3` | `sup excess = 2` |
| `equality.cpp` | (earlier proof) Equality lemma: with no outer pair, d − e = 2 forces conditions (1)–(4) | `g++ -O2 -o equality equality.cpp && ./equality` | overall max 2, max with a violated condition 1 |
| `prefix.cpp` | (earlier proof) Prefix lemma: admissible prefixes, tail periodicity, and the "local window + two far rules" test against the full test | `g++ -O2 -o prefix prefix.cpp && ./prefix 150` | `mismatches=0 tail-period-violations=0 impure-prefixes=0` |
| `auto4.cpp` | T(n,4) ≤ n+2 for all n ≥ 2: automaton forbidding triangles of extent ≤ 10 plus all split-pair triangles (x,y),(x,y+2),(z,y+1) | `g++ -O2 -std=c++17 -o auto4 auto4.cpp && ./auto4 4 10 3` | `sup excess = 3, for n>=2: 2` (about 4.4M states, ~1–2 min) |
| `check_cert4.cpp` | Independent certificate checker for T(n,4) ≤ n+2: re-derives every transition from the rules and checks a potential F (start 0, monotone along edges, ≤ 2 after two columns) | `CERT=cert4.bin ./auto4 4 10 3`, then `g++ -O2 -std=c++17 -o check_cert4 check_cert4.cpp && ./check_cert4 cert4.bin` | `CERTIFICATE ACCEPTED` (4,434,507 states, 14,279,146 transitions); a tampered certificate is rejected |
| `prefix4.cpp` | Exhaustive list of admissible 4-row prefixes (profile bounds for odd n) | `g++ -O2 -std=c++17 -o prefix4 prefix4.cpp && ./prefix4 41` | 1162 prefixes of length 41 |
| `auto4two.cpp` | 4-row prefix lemma: two-speed product automaton (copy B two columns per step, copy A one) | `g++ -O2 -std=c++17 -o auto4two auto4two.cpp && ./auto4two 10 6` | `... extends 6 more steps: 0`; with `TRACE=pre41.txt` (made by `ALL=1 ./prefix4 41`, lines starting with two spaces) all 1162 real prefixes accepted; with `NOMID=1` (triangle (1,y),(2m-1,y),(m,z) switched off): 299,940 violations |
| `auto4fin.cpp` | Odd n: no complete configuration with n+2 points survives | `g++ -O2 -std=c++17 -o auto4fin auto4fin.cpp && ./auto4fin 10 6` | `surviving all checks: 0`; with `NOEND=1` (final check of the triangle (1,y),(n,y),(m,z) switched off): 2656 |
| `verify4.py` | Independent check of T(n,4) for n ≤ 63 (Python; distance-multiset isosceles test, two-sided profile pruning) | `python verify4.py 4 63` | same values as `strip 4 63`; excess 3,2,…,2,1,2,2, then 2/1 for even/odd n ≥ 14 (~20 min) |
| `check_two.cpp` | Independent certificate checker for both two-speed automata: recomputes all base and product transitions from the rules and checks that the certificate contains the start states, is closed, and has no bad state | `CERT=cert_pre.bin ./auto4two 10 6`, `CERT=cert_fin.bin ./auto4fin 10 6`, then `./check_two pre 10 cert_pre.bin` and `./check_two fin 10 cert_fin.bin` | both `CERTIFICATE ACCEPTED` (32,305 and 829,796 states; 41,892 and 1,098,880 transitions); dropping one state is rejected |
| `ladder5.cpp` | Short proof of T(n,4) ≤ n+2, part (a): a minimal counterexample is a "ladder" (prefix excess in {1,2}); ladders with all runs ≤ 5, grown from the left end | `g++ -O2 -std=c++17 -o ladder5 ladder5.cpp && ./ladder5 30` | `complete ladders: 0` (no prefix of length 15) |
| `ladfold.cpp` | Short proof of T(n,4) ≤ n+2, part (b): ladders with a longest run of length L ≥ 6, both sides grown from the leftmost longest run (args: `0 row L 12 12`, L = -1/-2 for symbolic L ≥ 13 of odd/even parity) | `g++ -O2 -std=c++17 -o ladfold ladfold.cpp && for r in 0 1; do for L in 6 7 8 9 10 11 12 -1 -2; do ./ladfold 0 $r $L 12 12; done; done` | every line ends with `can still fail=0`; with `ENDLV=2` (target excess 2) frames {01}2^L{01} are found |
| `oddlad5.cpp` | Short proof of T(n,4) ≤ n+1 for odd n ≥ 15, part (a): minimal odd counterexample with all runs ≤ 5, excess-profile bounds | `g++ -O2 -std=c++17 -o oddlad5 oddlad5.cpp && ./oddlad5 60` | `counterexamples: 0` (17,728 nodes); with `TGT=1` sets with n+1 points are found; `NPAR=0` (even n, target n+2): 0 sets with runs ≤ 5 for n ≥ 22 |
| `oddfold.cpp` | Same, part (b): longest run L ≥ 6, sides keep their distances to both ends (exact up to 14, then parity) | `g++ -O2 -std=c++17 -o oddfold oddfold.cpp && ./oddfold 0 <row> <L> 12 12` for rows 0,1 and L = 6..29, -1, -2 | all 52 cases `can still fail=0` (row 1 with L ≥ 18 needs ~5 GB and 10–20 min); with `NPAR=0 MINN=14` (even n) frames are found |
| `stripev.cpp` | Extremal 4-row sets for even n: exact search with the bound \|S\| ≥ n+2 (odd n and smaller n use the proved values of T(n,4)), lists all optimal sets | `g++ -O2 -std=c++17 -o stripev stripev.cpp && EVENONLY=1 ./stripev 4 256 22` | `#opt=2n+16` for every even n in [22,256], every set in families F1–F6 (n=256 takes a few seconds) |
| `twoRun.cpp` | Lemma "two runs": all words H1 r^a s^b H2 with two-point end columns | `g++ -O2 -std=c++17 -o twoRun twoRun.cpp && ./twoRun 14 60` | `valid two-run sets=2n+16` for every even n in [14,60] |
| `attach.cpp` | Extremal sets, step 1: an F1–F6 block of length l ≥ 14, an empty column, and any tail never form an extremal set of even length ≥ 22 | `g++ -O2 -std=c++17 -o attach attach.cpp && ./attach 100 && SIG=1 ./attach 100` | both lines: `complete sets found=0, nodes=243660, deepest Y=12` (10,384 blocks) |
| `attsig.cpp` | Signatures of the blocks used by `attach` (last 20 columns, far rows, far-shadow table) | `g++ -O2 -std=c++17 -o attsig attsig.cpp && ./attsig 100 1000` | `signatures for l<=100: 120 ... new signatures: 0` |
| `leftend.cpp` | Extremal sets, step 2: all left ends of length K (profile bounds, single points from column 16, empty columns only up to 14) | `g++ -O2 -std=c++17 -o leftend leftend.cpp && ./leftend 61` | `left ends 248, types 32 ... non-singleton columns beyond the allowed gap: 0; rows split into >=3 pieces: 0; rows split into 2 pieces: 0` |
| `singw.cpp` | Extremal sets, step 3: isosceles-free words of single points; the middle (without 2 columns at each end) is a staircase | `g++ -O2 -std=c++17 -o singw singw.cpp && ./singw 64 2` | `B=2: longest word with non-staircase middle: 12` (~2 min) |
| `sym5.cpp` | T(n,5) ≤ n+2 for n ≥ 205: symbolic search for a minimal counterexample (runs of length ≥ 16 are symbolic, 16+2t / 17+2t; α-triangles as linear constraints; Fourier–Motzkin with integer rounding) | `g++ -O2 -static -o sym5 sym5.cpp && TGT=3 NMIN=205 ./sym5` | `nodes=9768364 found=0 ... unknownFM=0` (~16 min); controls: `GUIDE="<word>" TGT=2 ./sym5` follows one extremal shape (all 328 found); `WORDS=file` realizes symbolic words and checks all triples |
| `indep5.cpp` | Independent implementation of the same search (whole runs as segments, exact rational simplex + case split) | `g++ -O2 -static -o indep5 indep5.cpp && ./indep5` | `nodes=12668646 found=0 ... unknowns=0`; with `TGT=2` extremal sets are found |
| `symk.cpp` | `sym5` for k = 3,4,5,6 rows (`K`, `NPAR` = parity of n, `TGT`, `NMIN`) | `K=3 NPAR=1 TGT=2 NMIN=21 ./symk`, `K=4 NPAR=1 TGT=2 NMIN=41 ./symk`, `K=5 TGT=3 NMIN=205 ./symk` | `found=0` (206, 59604, 9768364 nodes); with `NPAR=0 TGT=2` the extremal even sets for k=3,4 |
| `symk_run.py` | Resumable parallel driver for `symk`: splits the search into jobs of bounded size and saves the open jobs and totals | `K=5 TGT=3 NMIN=205 python symk_run.py ./symk state5 2 100000` | the same totals as a direct run of `symk` (`DONE nodes=9768364 found=0 unknownFM=0`) |
| `indep4.cpp` | Independent re-implementation of the 4-row checks (ladder, odd ladder, two runs, attach, left ends, single-point words, exact values) | `g++ -O2 -static -o indep4 indep4.cpp && ./indep4 <mode>` with mode = ladder, odd, tworun, attach, leftend, singw, exact | same counts as the original programs |
| `lean/` | Lean 4 + Mathlib formalization of the hand-proved lemmas (types, shadow, vertical pair, long triangles for k rows, cutting, full column) the bounded-excess theorem for every k, T(n,2) = n, Wu's conjecture for three rows (`IsoStrip.Three.wu`) with the extremal sets for even n, T(n,4) ≤ n+2 (`IsoStrip.Four.card_le`) T(n,4) and T(n,5) for all n (`IsoStrip.Four.T4_eq`, `IsoStrip.Five.T5_eq`) and the extremal four-row sets for even n ≥ 14 (`IsoStrip.Four.extremal_card`) | `cd lean && lake exe cache get && lake build` | `Build completed successfully`, no `sorry` |
| `onestep.cpp` | Growth of the excess with the number of rows (thm:growth): checks all triples of the sets with one end (seven values of k up to 72) and with two ends (five values of k up to 62, both parities of n) | `g++ -O2 -static -o onestep onestep.cpp && ./onestep` | `bad=0` in every line; excess 3 for k = 54 (one end), 5 for k = 44 (two ends) |
| `six/heads.cpp` | Six rows: all ends up to the first clean column, and all transitions between two clean columns | in `six/`: `g++ -O2 -static -o heads heads.cpp && ./heads heads 6 80 12 heads12.bin && ./heads local 6 90 -2 4 -1 exc.bin` | 11792 ends (P=1: 11414, P=2: 372, P=3: 6), 349568 nodes; no transition with a positive delta, 76531548 nodes; writes the two `.bin` files that the next two programs read |
| `six/symf.cpp` | Six rows, upper bound for all n at once: joins two ends with runs of variable length | `g++ -O2 -static -o symf symf.cpp && ./symf 35`, control `./symf 1` | `found=0` twice; the control finds sets with n+4 points exactly for n = 18, 20, 24, 26, 34 |
| `six/final.cpp` | The same with explicit lengths (args: largest n, excess of the left end) | `g++ -O2 -static -o final final.cpp && ./final 120 2 && ./final 60 3` | the same n and the same counts as the control |
| `six/naive.cpp` | Independent check of the ends and transitions: tests every triple directly | `g++ -O2 -static -o naive naive.cpp && ./naive heads 12`, `./naive local r -2 4` for r = 0, 1, 2 | the same numbers of words and nodes as `heads` |
| `check_six.py` | Counterexamples to Wu's Conjecture 1 for six rows: all triples of two explicit sets | `python check_six.py` | `6x12: 17 points, isosceles triangles: 0`; `6x17: 22 points, isosceles triangles: 0` |
| `prefix_check.py` | Independent re-implementation of the prefix enumeration | `python prefix_check.py 26` | 8/7 prefixes per length, tails periodic |
| `runlen.cpp` | Longest isosceles-free word with one point per column and neighbouring columns in different rows (prop:runs) | `g++ -O2 -static -o runlen runlen.cpp && ./runlen 11 600` | k = 2..11: L = 2, 3, 6, 10, 11, 23, 40, 57, 70, 70 |
| `runlen_check.py` | Independent breadth-first version of `runlen` | `python runlen_check.py 8` | the same values for k = 2..8 |
| `runlen2.cpp` | Second independent program for `runlen` (every pair of points closes the later cells that complete an isosceles triangle) | `g++ -O2 -static -o runlen2 runlen2.cpp && ./runlen2 11` | the same values for k = 2..11 |

## Notes

- `strip <rows> <maxN> [enumFrom]` prints T(n, rows) for n = 1..maxN. If `enumFrom` is given, it also lists all optimal configurations for n ≥ enumFrom.
- Environment variable `SPAN=w` forbids only triangles spanning at most w columns. `BSCAN=1` prints the maximum size for each fixed size of the middle row.
- `strip.cpp` uses `bitset<256>`, so rows × n must be at most 255. For `strip 6 75` change it to `bitset<512>` and `colMask[100]` to `colMask[200]`.
- Do not compile with `-march=native` under MinGW on Windows: AVX stack alignment there can crash the program.

## Acknowledgement

The proof and this code were developed with the assistance of an AI system (Claude, Anthropic).

## License

MIT, see `LICENSE`.
