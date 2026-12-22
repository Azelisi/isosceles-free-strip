# IsoStrip: Lean 4 formalization

Lean 4.37.1, Mathlib `v4.37.1`. Build:

```
lake exe cache get
lake build
```

Every theorem compiles without `sorry`; `#print axioms` shows only `propext`, `Classical.choice`
and `Quot.sound`.

The file `Axioms.lean` prints the axioms of the main theorems (`lake env lean Axioms.lean`). GitHub Actions builds the project and runs this check.

A plain `lake build` compiles several large files at once and can need more than 27 GB of memory. On a smaller machine build the largest files one at a time first, as in
`.github/workflows/lean.yml`; the largest one needs about 11 GB.

## Definitions (`IsoStrip/Basic.lean`)

- a point is `ℤ × ℤ` (column, row); `d2` is the squared distance; `cross A B C` is twice the signed area;
- `IsIso A B C`: `cross A B C ≠ 0` and two of the three squared side lengths are equal
  (non-collinear points are automatically distinct);
- `IsoFree S`: no three points of `S` satisfy `IsIso`;
- `InStrip n k P`: `1 ≤ x ≤ n`, `0 ≤ y < k`.

## Formalized lemmas

| Paper label | Lean name | File | Notes |
|---|---|---|---|
| `lem:types` (I)–(V) | `types_I`, `types_II_a`, `types_II_b`, `types_III_a`, `types_III_b`, `types_IV`, `types_V_a`, `types_V_b` | `Types.lean` | signs `ε, δ ∈ {±1}`; each triple is shown to be a non-degenerate isosceles triangle |
| `lem:shadow` | `shadow`, `shadow_two_rows` (core: `shadow_isIso`) | `Elementary.lean` | `p ≠ q`, `p + q = 2z`; the "heavy column" remark is the direct consequence |
| `lem:vpair` | `vpair` | `Elementary.lean` | |
| `lem:long` | `long_triangle_gen`, `long_triangle_four`, `long_triangle_five`, `long_triangle_six` | `Long.lean` | general `k` rows, see below |
| `lem:cut` | `cutting` (general), `cutting_four` (paper's case) | `Cut.lean` | stated over `Finset`, see below |
| `lem:fullcol` | `fullcol` | `FullCol.lean` | holds for `n ≥ 2` |
| `lem:roth` | `large_doubling` (core: `ruzsa_model`) | `AddComb.lean` | Roth (`roth_3ap_theorem`) and Plünnecke–Ruzsa from Mathlib; the modelling argument is proved here |
| `thm:bounded` | `bounded_excess` (core: `core_bound`) | `Bounded.lean` | `T(n,k) ≤ n + C_k` for every `k`; uses only type α (`alpha_mid`) |
| `cor:special` | `few_special_columns` | `Bounded.lean` | `|S| ≥ n` ⇒ boundedly many empty columns and columns with ≥ 2 points |
| `lem:steps`, `thm:growth` | `Growth.key`, `Growth.growth`, `Growth.growth_two_eventually`, `Growth.growth_rate`, `Growth.excess_unbounded` | `Growth.lean`, `GrowthRate.lean` | (a) `T(n,k) ≥ n + |P| - 1` for all `n ≥ 1`; (b) `T(n,k) ≥ n + |P| + |Q| - 2` for all large `n`; `T(n,k) ≥ n + (1/200) k / log k` for large `k` with Chebyshev's bounds from Mathlib (the constant `1/2` of the paper uses the prime number theorem and is not formalized) |
| `lem:stretch`, `lem:cover`, `thm:structure` | `Blocks.ap_of_run`, `Blocks.cover`, `Blocks.structure_thm` | `Blocks.lean` | for sets without triangles of type α and with `|S| ≥ n` |
| `lem:tworows` | `Remarks.two_rows` | `Remarks.lean` | two rows contain together at most `n + 3` points |
| `prop:runs` for `k ≤ 8` | `Runs.runs`, `Runs.len_sharp` | `Runs.lean`, `RunsAll.lean` | blocks with more than `L_k` columns lie in one row; `L_k` is optimal for words; the search runs in the kernel |
| `prop:append` | `Remarks.append_run` | `Remarks.lean` | `T(n,k) + N ≤ T(N,k+1) + n + k^2` for `N ≥ n + k^2`: the excess for one `n` survives for all large `N` |
| `prop:behrend` | `Remarks.alpha_excess`, `Remarks.alpha_excess_eventually` | `Remarks.lean` | triangles of type α alone allow an excess of `exp((log k)^2/64)` in `k` rows for some `n`, and in `k + 1` rows for all large `n`; Behrend's bound from Mathlib |
| `lem:back` | `Back.back_bdd`, `Back.back_iter` | `Back.lean` | explicit parameters and an explicit bound for the partner |
| `prop:transfer`, second part of `thm:general` | `Periodic.transfer`, `Periodic.periodic` | `Periodic.lean` | explicit threshold and period |
| `lem:stable`, `thm:periodic` | `Periodic.rect_stable`, `Periodic.eventually_periodic` | `Families.lean` | `T(n+p,k) = T(n,k) + p` for `n ≥ n0` |
| `thm:effective` | `Effective.effective`, `Effective.excess_computable` | `Effective.lean` | `T`, the threshold, the period and the limiting excess are primitive recursive |
| `lem:formula`, `thm:geneff` | `Formula.holds_congr`, `Formula.HB_iff`, `Formula.general_effective` | `Formula.lean` | computability for general families; a formula is given as a word |
| bounds and periodicity for definable families | `Periodic.general` | `Presburger.lean` | Presburger definability in the sense of Mathlib |
| `cor:rect` | `Periodic.rect_lattice` | `Families.lean` | cells `1 × √lam`, every real `lam > 0` |
| `prop:seven`, `prop:nine` | `Examples.seven`, `Examples.nine` | `Shapes.lean`, `Examples.lean` | a finite list of shapes is checked by the kernel |
| upper bound for `E(k)` | `Upper.upper` | `Upper.lean` | conditional: `StrongRoth` (Kelley–Meka, Bloom–Sisask) is a hypothesis |
| `thm:n+2` | `card_le` | `ThreeRows.lean` | `T(n,3) ≤ n + 2` for every `n ≥ 0`; kernel-checked certificate |
| lower bound, even `n` | `wu_even` (`lowerSet_isoFree`) | `ThreeLower.lean` | `T(n,3) = n + 2` for even `n ≥ 6` |
| `thm:odd`, `lem:patterns` | `card_le_odd` (`Inv`, `inv_step`), `wu_odd` | `ThreeOdd.lean` | `T(n,3) ≤ n + 1` for odd `n ≥ 3`, `= n + 1` for odd `n ≥ 5` |
| `thm:main` (Wu's conjecture) | `wu` | `ThreeOdd.lean` | for `n ≥ 5`: `T(n,3) = n + 2` (even `n`), `n + 1` (odd `n`) |
| `cor:extremal3` | `extremal_even` | `ThreeExtremal.lean` | even `n ≥ 8`, `#S = n + 2` ⇒ `S` is `lowerSet n` or its reflection (`reflSet`) |
| `thm:two` via `rem:two` | `two_rows` | `TwoRows.lean` | `T(n,2) = n` for `n ≥ 4` |
| `thm:four` | `Four.card_le`, `Four.even_eq` | `Four/Main.lean` | `T(n,4) ≤ n + 2` for `n ≥ 2`; `= n + 2` for even `n ≥ 6` |
| `thm:four-odd` | `Four.card_le_odd`, `Four.odd_eq` | `Four/Odd.lean` | `T(n,4) = n + 1` for odd `n ≥ 15` |
| `thm:four-all` | `Four.T4_eq` | `Four/Small.lean` | `T(n,4)` for every `n ≥ 1` |
| `thm:five` | `Five.T5_eq`, `Five.five_eq` | `Five/Main.lean` | `T(n,5)` for every `n ≥ 1`; `= n + 2` for `n ≥ 22` |
| `thm:extremal` | `Four.extremal`, `Four.extremal_card` | `Four/EvenSets.lean` | even `n ≥ 14`: the sets of `n + 2` points are the `2n + 16` listed words |

### `lem:long`

Extent `≥ E` means `E ≤ |Δx|` for some pair of the three points (`ExtentGE`). Type α:
`B, C` in one row, `B.1 + C.1 = 2 A.1`; type β: `B, C` in one column, `B.2 + C.2 = 2 A.2`.

- `long_triangle_gen`: all three rows in `[0, k)`, `|AB| = |AC|`, non-degenerate, and
  extent `> (k-1)^2`, or extent `≥ (k-1)^2` when `(k-1)^2` is even (k odd) ⇒ type α or β.
- `long_triangle_four`: `k = 4`, extent `≥ 10` (the paper's statement).
- `long_triangle_five`: `k = 5`, extent `≥ 16` suffices.
- Both bounds are sharp (`example`s in `Long.lean`):
  `(0,0),(5,0),(-4,3)` has extent 9 in 4 rows, `(0,0),(8,1),(-7,4)` has extent 15 in 5 rows;
  both are isosceles with apex `(0,0)` and are of neither type.

### `lem:cut`

`Admissible n k S`: `S` is in `[1,n] × [0,k)`, isosceles-free, and has no full column.
`excess S c = |{P ∈ S : P.1 ≤ c}| - c` (the paper's `P(c)`).

`cutting`: for `k ≤ t + 2`, `1 ≤ n`, `S` admissible with `|S| > n + t`, and every admissible set on
a strip of length `m` with `1 ≤ m < n` having at most `m + t` points, we get `n ≥ 2`,
`1 ≤ P(c) ≤ t` for `1 ≤ c ≤ n-1`, and `t < P(n) ≤ 2t`.
`cutting_four` is the case `k = 4, t = 2`: `P(c) ∈ {1,2}` and `P(n) ∈ {3,4}`.
The right part is translated to start at column `1` (`rightPart`); isosceles-freeness is preserved
by `isIso_translate`.

### `lem:fullcol`

`fullcol`: `n ≥ 2`, `S` isosceles-free in `[1,n] × [0,4)`, column `x` full ⇒ `|S| ≤ n + 2`, and
`|S| ≤ n + 1` if `1 < x < n`. The counting follows the paper: columns at distance 1–3 are empty
(`fc_near`), other columns use rows 0 and 3 only (`fc_rows`, via `vpair`), a double column
empties the columns at distance 3 (`fc_jump`), and no three consecutive double columns
(`fc_mid`, via `shadow`). The charging argument is the abstract `one_side`, applied on each side of
column `x` (`fc_side`).

### `thm:bounded`, `lem:roth`, `cor:special`

`large_doubling K`: there is `C` such that every 3AP-free `Z : Finset ℤ` with `C ≤ #Z` has`
`K * #Z < #(Z + Z)`. `ruzsa_model`: if `D ⊇ (Z+Z)-(Z+Z)` and `2 #D ≤ N`, some `Z' ⊆ Z` with`
`#Z ≤ 4 #Z'` has a map `f : ℤ → ZMod N` with `f a + f c = f b + f e → a + c = b + e` on `Z'`.`
`bounded_excess k`: `∃ C, ∀ n S, S ⊆ [1,n] × [0,k) → IsoFree S → #S ≤ n + C`.`
`few_special_columns k`: under `n ≤ #S` also `#(emptyCols n k S) ≤ C` and `#(multiCols n k S) ≤ C`.`
The constant is `2 k^2 C(2k^2+1)`, as in the paper.

### Periodicity (`Back.lean`, `Blocks.lean`, `Periodic.lean`)

`T F n k` is the largest size of a subset of `[1,n] × [0,k)` that contains no member of `F`; a family `F` is a predicate on `s`-tuples of
points, and `Iso` is the family of isosceles triangles (`T_iso_spec`).

- `Back.Eqv A C M v w`: the integer vectors `v`, `w` satisfy the same inequalities `0 < a • v + c` with `|a i| ≤ A`, `|c| ≤ C`, and are
  congruent modulo `M`. `Back.back`: if `v`, `w` are equivalent for larger explicit parameters, every further coordinate of `v` has a
  partner for `w`. This replaces quantifier elimination.
- `Blocks.structure_thm`: `[1,n]` is cut into `num k C0` blocks; each is a single column or has one point in every column, and its content depends only
  on the column modulo `per k`.
- `Periodic.transfer`: if `n` and `n'` are equivalent, a set for `n` gives a set for `n'` with the same excess. The ends of the blocks are moved
  with `back`, and a member of `F` in the new set is pulled back to the old one.
- `Periodic.periodic`: the explicit threshold and period are `(par k C0 s q).2.1` and `(par k C0 s q).2.2`.

### Long blocks (`Runs.lean`, `RunsAll.lean`)

`Short k L`: every word with one point per column in `k` rows, neighbouring columns in different rows and more than `L` columns contains an isosceles triangle.
`Runs.search k L` is an exhaustive search in which every pair of points closes the later cells that complete a triangle (bit masks); `short_of_search` is its
soundness, and `runs_of_short` applies it to the blocks of `structure_prog`. `RunsAll.lean` runs the search for `k ≤ 8` with `decide +kernel` (about 90 seconds and 11 GB) and
checks a word of length `L_k` for each `k`. The values for `k = 9, 10, 11` come from `runlen.cpp` and `runlen2.cpp` only.

### Computability for general families (`Formula.lean`)

`Formula.Fm` are the formulas of `(ℕ, +, <)`; the atoms are inequalities between linear forms with natural coefficients. `Fm.Holds` is the truth of
a formula, `Fm.code` its word (a list of symbols in Polish notation), and `fam s φ` the family of `s`-tuples of points defined by `φ`, whose variables are first the `s` columns, then the `s` rows.

- `holds_congr`: the truth of `φ` depends only on the inequalities and congruences with the parameters `φ.dep`; a quantifier costs one `Back.up`.
- `HB_iff`: the quantifiers can be bounded explicitly (this uses `Back.back_bdd`).
- `general_effective`: primitive recursive functions of the word of `φ`, of `s` and `k` (and `n`) give `T (fam s φ) n k`, a threshold, a period and the limiting excess.

### Three rows (`ThreeRows.lean`, `ThreeLower.lean`, `ThreeOdd.lean`)

`card_le`: `0 ≤ n`, `S ⊆ [1,n] × [0,3)`, `IsoFree S` ⇒ `#S ≤ n + 2`. A column is a 3-bit mask, a state is the last four columns (`state`, a number `< 4096`), and
`φ` is a potential on states with `φ(0) = 2`. For every state `s` and column `c` either
`|c| + φ(s') ≤ φ(s) + 1`, or the five columns `s, c` contain an isosceles triangle, whose three
points are stored as a witness. `PHI` and `WIT` pack `φ` (2 bits per state) and the witnesses
(12 bits per pair) into two natural numbers; `cert` checks all `4096 · 8` cases by
`decide +kernel`, so the check is done by the kernel and no `native_decide` axiom is used.
Summing `step` over the columns (`sum_le`) gives `#S - n ≤ φ(0) = 2`. The tables are produced by
`gen_three.cpp` (`g++ -O2 -o gen_three gen_three.cpp && ./gen_three`, two numbers: `PHI`, `WIT`), but only
the kernel check matters.

`wu_even`: for even `n ≥ 6` the set `{(1,0),(1,1),(n,0),(n,1)} ∪ {(x,2) : 2 ≤ x ≤ n-1}`
(`lowerSet`) is isosceles-free with `n + 2` points, so with `card_le` we get `T(n,3) = n + 2`.
This is the even case of Wu's conjecture for three rows.

`card_le_odd` (`ThreeOdd.lean`) is the proof of `thm:odd` in Section `sec:odd` (`lem:patterns`); it needs
no base cases and no induction on `n`. If `#S = n + 2`, the inequalities of `step` sum to an equality, so every step is
tight and the last state has potential `0` (`tight_all`). By induction on `L`, the first `L` columns
of `S` follow a pattern (`Inv`): one of 56 explicit words for `L ≤ 8` (`cdata`), and for `L ≥ 9` a
head column, a run of a single column type and a tail of at most three columns (`sdata`: 16
patterns for even `L`, 6 for odd `L`). For every pattern and every next column, `ccert`/`scert`
check that the extension is again a pattern, or that the step is not tight, or give an isosceles
triangle: an explicit one for `L ≤ 8`; for `L ≥ 9` one inside the last five columns, or, for even
`L`, the triangle `(1,y), (L+1,y), (L/2+1,y')` with apex in the run (`types_I`). No pattern of odd
length `L ≥ 3` has potential `0` (`ccomplete`, `scomplete`). All four checks run in the kernel
(`decide +kernel`, a few seconds). The data are produced by `gen_odd.cpp` (it writes
`odd_data.lean`). `wu_odd` adds the lower bound (`lowerSet (n-1)` for `n ≥ 7`, an explicit set for
`n = 5`), and `wu` combines both parities.

`extremal_even` (`ThreeExtremal.lean`): the same induction with `L = n` even leaves only the patterns with
potential `0` at the end, the frame `(3, 4, [3])` and its reflection `(6, 1, [6])` (`extS`, and `ext8` for
`n = 8`); `eq_of_colMask` turns equal column masks into equal sets.

`two_rows` (`TwoRows.lean`): `PHI2`, `WIT2` (from `gen_two.cpp`) give a potential for columns in rows `0, 1`
with `phi2 0 = 1` (`cert2`), so `#S ≤ n + 1`; if `#S = n + 1` all steps are tight, and `start2` checks all
`4^4` choices of the first four columns. The lower bound is a full row (collinear).

### Four rows (`Four/`)

`Data.lean` (7 MB, from `gen_four.cpp 256 > IsoStrip/Four/Data.lean`) holds 75,555 records in 296
blocks: the key of a state (six columns of four bits and four flags), its potential `phiI ≤ 3`, and for
each of the 16 columns either the next state or a witness (a flag with two points of the new column, or
three points of the window). `Defs.lean` defines the check `okI`; `Cert0.lean` … `Cert11.lean` check
it block by block with `decide +kernel` (one theorem per block keeps the kernel's memory at about 6 GB
per file; about two minutes per file). `Bound.lean` follows the certificate along an isosceles-free
set (`idx`, `skey`, `walk`) and gets `#S ≤ n + 3`; `TightData.lean` (from `gen_four.cpp 256 file`)
and `Tight.lean` exclude `#S = n + 3` for `n ≥ 2` by the pattern induction of `thm:four`. `Main.lean`
combines them. Building all of `Four/` takes about 30 minutes of CPU; do not build more than three
certificate files at once on a machine with 32 GB.

Sets with `n + 2` points: `OddDefs.lean` defines, for either parity of `n`, a search over the first 36 columns
(`explore`) and a check that a list of shapes `H r^a s^b T` is closed under adding a column (`shStep`).
`Search.lean` proves that every prefix of a set with `n + 2` points is a node of the search or has a shape from the
list (`stepK_sound`, `pass_of_card`), given the bound `m + 1` for odd `15 ≤ m < n` (`hyp_of_card`).

- Odd `n`: `OddData.lean` (702 shapes, `gen_four_odd 36 9 file 1`), `OddCert.lean`; `Odd.lean` is the strong
  induction. `Small.lean` runs the same search to length 11 and gives `T4_eq`.
- Even `n`: `EvenData.lean` (706 shapes, `gen_four_odd 36 9 file 0`), `EvenDefs.lean` (the list `codes n` of the
  extremal words), `EvenCert.lean`; `Even.lean` proves that every set of `n + 2` points is a listed word (`classify`).
  `EvenLoc.lean` checks the words with runs of at most 12 columns, and `EvenSets.lean` reduces all words to these,
  so all listed words are isosceles-free, and counts them.

`OddCert`, `EvenCert` and `EvenLoc` take 2.5 to 4.5 minutes each and up to 10 GB; do not build them at the same time
on a machine with 32 GB.

### Five rows (`Five/`)

A set is a function `f` from columns to 5-bit masks (`Good f n`), `cnt f n` is its number of points in the first `n` columns, and
`Bd n` is the statement `cnt f n ≤ n + g n` for all `f`. `Main.lean` proves `Bd n` by strong induction (`bound`).

- `Defs.lean`, `Sound.lean`: a depth-first search `go` over words of columns with a parameter record `Par` (which counts are allowed, which
  nodes are leaves), and its soundness `go_sound`. `Data.lean` (from `gen_five.py`) lists the triangles of extent at most 15 that are not of type α or β; the
  search tests them by bit operations and forbids α and β triangles at every distance.
- `n ≤ 51`: `BaseDefs.lean`, `BaseSound.lean` (`base_case`), and `Base0.lean` … `Base18.lean` with the 74 parts of the search (from `gen_five_base.cpp`).
- `n ≥ 52`: `FarDefs.lean` (`loc_ok`, `dep_ok`), `First0.lean`, `First1.lean` (from `gen_five_first.cpp`), and `Far.lean` (`far_case`) with the lemmas of the
  paper: `first_clean`, `loc`, `dep`.
- `Lower.lean`: sets with `n + g n` points, and the passage between functions and `Finset`s of points.

Every part of the searches is one theorem proved by `decide +kernel`. A `Base` or `First` file takes one to two minutes and about 4 GB; build them one
after another on a machine with 32 GB.

## Differences from the paper

No statement needed correction. Remarks:

- `lem:fullcol` is true for `n ≥ 2`, not only `n ≥ 4` (this matches `T(2,4)=4`, `T(3,4)=5`).
- `lem:long`: the bound 10 for four rows is sharp; for five rows 16 suffices (not 17) because
  `|h_B| + |h_C|` and `|h_B| - |h_C|` have the same parity; 16 is sharp too.
- `lem:cut` needs the minimality only for lengths `1 ≤ m < n`; `n ≥ 2` is derived, not assumed.
