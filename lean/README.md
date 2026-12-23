# The Lean project

Lean 4.37.1 with Mathlib `v4.37.1`.

```
lake exe cache get
lake build
lake env lean Axioms.lean
```

There is no `sorry`, no `native_decide` and no added axiom: [`Axioms.lean`](Axioms.lean) prints the axioms of every theorem named in
[`docs/paper-A.md`](../docs/paper-A.md) and [`docs/paper-B.md`](../docs/paper-B.md), and only `propext`, `Classical.choice` and `Quot.sound` occur.

**Memory.** A plain `lake build` compiles several large files at once and can need more than 27 GB. On a smaller machine build the largest
files one at a time first, as in [`lean.yml`](../.github/workflows/lean.yml); the largest one needs about 11 GB.

## What to read

To see that the theorems say what the papers say, two files are enough:

1. [`IsoStrip/Basic.lean`](IsoStrip/Basic.lean), the definitions. A point is a pair (column, row) of integers. `IsIso A B C` means that
   the three points are not collinear and two of the three squared distances are equal. `IsoFree S` means that no three points of `S` satisfy
   `IsIso`. `InStrip n k P` means that `P` has its column in `1, …, n` and its row in `0, …, k - 1`.
2. [`IsoStrip/MainResults.lean`](IsoStrip/MainResults.lean), the main theorems, in terms of `maxSize n k`, which is T(n,k). The theorem
   [`MainResults.maxSize_isGreatest`](IsoStrip/MainResults.lean) confirms that `maxSize n k` is the largest size of an isosceles-free set, and
   [`MainResults.one_row`](IsoStrip/MainResults.lean) is the trivial case k = 1.

The proofs of these theorems are checked by Lean, so they need not be read. The rest of this page is a guide for those who want to.

## The files

| Folder | Content | Paper |
|---|---|---|
| `IsoStrip/Triangles` | small isosceles triangles (`Types`), long isosceles triangles (`Long`) | A, Sections 2 and 6; B, Section 1 |
| `IsoStrip/Two` | T(n,2) = n | A, Section 3 |
| `IsoStrip/Three` | upper bound n + 2 (`Upper`), sets with n + 2 points (`Lower`), odd n and Wu's conjecture (`Odd`), extremal sets (`Extremal`) | A, Sections 4 and 5 |
| `IsoStrip/Four` | upper bound n + 2 (`Main`), odd n (`Odd`), all n (`Small`), the 2n + 16 extremal sets (`EvenSets`) | A, Section 6 |
| `IsoStrip/Five` | T(n,5) for all n (`Main`) | A, Section 7 |
| `IsoStrip/Bounded` | sets without progressions (`AddComb`), T(n,k) ≤ n + C (`Main`), block structure (`Blocks`), long blocks lie in one row (`Runs`, `RunsAll`) | B, Sections 2, 3 and 6 |
| `IsoStrip/Periodic` | back and forth (`Back`), periodicity (`Main`), isosceles triangles and rectangular cells (`Families`), definable families (`Presburger`), computability (`Effective`, `Formula`) | B, Sections 4 and 5 |
| `IsoStrip/Growth` | sets built from primes (`Main`, `Rate`), seven and nine rows (`Shapes`, `Examples`), two rows, appending a run and Behrend's construction (`Remarks`), conditional upper bound (`Upper`) | B, Sections 2 and 6 |
| `generators` | the programs that wrote the data files | |

## Finite checks and data files

Several proofs contain a finite check, for example "for each of the 4096 states and 8 columns, the potential does not grow too much or there is an
isosceles triangle". Such a check is a function with value `true` or `false`, a theorem about what `true` means, and one evaluation of
the function by the Lean kernel (`by decide +kernel`). The data (potentials, lists of patterns) were found by programs, but they need not be
trusted: wrong data would make the check fail.

| Data | Written by |
|---|---|
| the numbers `PHI`, `WIT` in `Three/Upper.lean` | [`gen_three.cpp`](generators/gen_three.cpp) |
| `PHI2`, `WIT2` in `Two/Main.lean` | [`gen_two.cpp`](generators/gen_two.cpp) |
| `cdata`, `sdata` in `Three/Odd.lean` | [`gen_odd.cpp`](generators/gen_odd.cpp) |
| `Four/Data.lean` (7 MB), and `cdata`, `sdata` in `Four/TightData.lean` | [`gen_four.cpp`](generators/gen_four.cpp) |
| `Four/OddData.lean`, `Four/EvenData.lean` | [`gen_four_odd.cpp`](generators/gen_four_odd.cpp) |
| `Five/Data.lean` | [`gen_five.py`](generators/gen_five.py) |
| the table `okT` in `Five/Defs.lean` | [`gen_defs_tab.py`](generators/gen_defs_tab.py) |
| `Five/Base0.lean`, …, `Five/BaseAll.lean` (the search for n ≤ 51 in 74 parts) | [`gen_five_base.cpp`](generators/gen_five_base.cpp) |
| `Five/First0.lean`, …, `Five/FirstAll.lean` (the first run, in 7 parts) | [`gen_five_first.cpp`](generators/gen_five_first.cpp) |

`python check.py generators`, run in the main folder, runs all of them and compares the output with the files.

## How the longer proofs are organised

**Three rows.** A column is a 3-bit mask and a state is the last four columns. A potential on the states bounds the number of points
(`Upper`). For odd n and n + 2 points every step is tight, so the first L columns follow one of finitely many patterns, and no pattern of odd length
is complete (`Odd`).

**Four rows.** `Data` contains a certificate with 75,555 states for the bound n + 3; `Defs` defines the check, `Cert0` to `Cert11` run it,
and `Bound` follows it along a set. `TightData` and `Tight` exclude n + 3. For sets with n + 2 points, `OddDefs` defines a search over the first 36
columns and a check that a list of shapes H rᵃ sᵇ T is closed under adding a column; `Search` proves that this covers all sets, and `OddCert` and
`EvenCert` run it. `Even`, `EvenLoc` and `EvenSets` turn the result for even n into the list of extremal sets.

**Five rows.** `Defs` and `Sound` contain a depth-first search over columns and its soundness. `Base*` runs it for n ≤ 51. For
n ≥ 52, `Far` follows the paper with the lemmas `first_clean`, `loc` and `dep`; the finite part is in `FarDefs` and `First*`. `Main` combines both by induction on n.

**Periodicity.** `Periodic.T F n k` is the largest size of a subset of the grid without members of a family `F` of tuples of points. Two integer
vectors are equivalent if they satisfy the same linear inequalities and congruences up to given bounds; `Back` shows that equivalent vectors
have equivalent extensions. `Main` cuts the columns into blocks and moves the ends of the blocks.

**Computability.** `Formula` represents a formula of (ℕ, +, <) as a list of symbols and shows that T, a threshold, a period and the limiting excess are
primitive recursive functions of this list and of k (and n).
