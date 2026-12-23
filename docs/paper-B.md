# Paper B: Isosceles-free subsets of long grids: bounded excess and eventual periodicity

Where every numbered statement is verified. The names link to the file with the theorem; the namespace `IsoStrip` is omitted. `MainResults.…` is a restatement with as few
definitions as possible, so start there. `lean/Axioms.lean` prints the axioms of every name in this table, and `python check.py names`
checks that the table, the files and `Axioms.lean` agree.

| Paper | Statement | Lean | Remarks |
|---|---|---|---|
| Lemma 1 | Long triangles, k rows | [`long_triangle_gen`](../lean/IsoStrip/Triangles/Long.lean) |  |
| Lemma 2 | Two rows contain together at most n + 3 points | [`Remarks.two_rows`](../lean/IsoStrip/Growth/Remarks.lean) |  |
| Lemma 3 | Sets without three-term progressions have large doubling | [`large_doubling`](../lean/IsoStrip/Bounded/AddComb.lean) | Roth's theorem and the Plünnecke–Ruzsa inequality are taken from Mathlib |
| Theorem 4 | T(n,k) ≤ n + C_k | [`MainResults.bounded`](../lean/IsoStrip/MainResults.lean), [`bounded_excess`](../lean/IsoStrip/Bounded/Main.lean) |  |
| Corollary 5 | Few empty columns and few columns with several points | [`few_special_columns`](../lean/IsoStrip/Bounded/Main.lean) |  |
| Lemma 6 | In a stretch every row is an arithmetic progression | [`Blocks.ap_of_run`](../lean/IsoStrip/Bounded/Blocks.lean) |  |
| Lemma 7 | A partition of an interval into k progressions is periodic | [`Blocks.cover`](../lean/IsoStrip/Bounded/Blocks.lean) |  |
| Theorem 8 | Block structure | [`MainResults.blocks`](../lean/IsoStrip/MainResults.lean), [`Blocks.structure_thm`](../lean/IsoStrip/Bounded/Blocks.lean) |  |
| Lemma 9 | Back and forth | [`Back.back_bdd`](../lean/IsoStrip/Periodic/Back.lean), [`Back.back_iter`](../lean/IsoStrip/Periodic/Back.lean) |  |
| Proposition 10 | Transfer from n to n′ | [`Periodic.transfer`](../lean/IsoStrip/Periodic/Main.lean) |  |
| Theorem 11 | General forbidden families: bounds and periodicity | [`MainResults.general_families`](../lean/IsoStrip/MainResults.lean), [`Periodic.T_le`](../lean/IsoStrip/Periodic/Main.lean), [`Periodic.periodic`](../lean/IsoStrip/Periodic/Main.lean), [`Periodic.general`](../lean/IsoStrip/Periodic/Presburger.lean) |  |
| Lemma 12 | Isosceles triangles are a stable family | [`Periodic.rect_stable`](../lean/IsoStrip/Periodic/Families.lean) |  |
| Theorem 13 | T(n+p,k) = T(n,k) + p for n ≥ n₀ | [`MainResults.eventually_periodic`](../lean/IsoStrip/MainResults.lean), [`Periodic.eventually_periodic`](../lean/IsoStrip/Periodic/Families.lean) |  |
| Corollary 14 | Grids with rectangular cells | [`MainResults.rectangular`](../lean/IsoStrip/MainResults.lean), [`Periodic.rect_lattice`](../lean/IsoStrip/Periodic/Families.lean) |  |
| Theorem 15 | T(n,k), n₀(k), p(k) and E(k) are primitive recursive | [`MainResults.computable`](../lean/IsoStrip/MainResults.lean), [`Effective.effective`](../lean/IsoStrip/Periodic/Effective.lean) |  |
| Lemma 16 | Formulas depend on finitely many inequalities and congruences; bounded quantifiers | [`Formula.holds_congr`](../lean/IsoStrip/Periodic/Formula.lean), [`Formula.HB_iff`](../lean/IsoStrip/Periodic/Formula.lean) |  |
| Theorem 17 | Computability for definable families | [`Formula.general_effective`](../lean/IsoStrip/Periodic/Formula.lean) | a formula is given as a word in Polish notation |
| Theorem 18 | Growth: sets built from primes; E(k) ≥ (1/2 − o(1)) k / log k | [`MainResults.growth_one_end`](../lean/IsoStrip/MainResults.lean), [`MainResults.growth_two_ends`](../lean/IsoStrip/MainResults.lean), [`MainResults.growth_rate`](../lean/IsoStrip/MainResults.lean), [`Growth.growth`](../lean/IsoStrip/Growth/Main.lean), [`Growth.growth_two_eventually`](../lean/IsoStrip/Growth/Main.lean), [`Growth.growth_rate`](../lean/IsoStrip/Growth/Rate.lean) | (a) and (b) as in the paper; the rate **with some constant c > 0 instead of 1/2** |
| Lemma 19 | The equation behind Theorem 18 | [`Growth.key`](../lean/IsoStrip/Growth/Main.lean) |  |
| Proposition 20 | T(n,7) ≥ n + 4 for even n ≥ 18 | [`MainResults.seven_rows`](../lean/IsoStrip/MainResults.lean), [`Examples.seven`](../lean/IsoStrip/Growth/Examples.lean) |  |
| Proposition 21 | T(n,9) ≥ n + 5 for even n ≥ 32 | [`MainResults.nine_rows`](../lean/IsoStrip/MainResults.lean), [`Examples.nine`](../lean/IsoStrip/Growth/Examples.lean) |  |
| Proposition 22 | Long blocks lie in one row, 2 ≤ k ≤ 11 | [`Runs.runs`](../lean/IsoStrip/Bounded/RunsAll.lean), [`Runs.len_sharp`](../lean/IsoStrip/Bounded/RunsAll.lean) | **Lean for k ≤ 8**; k = 9, 10, 11: [programs](programs.md#any-number-of-rows) |
| Proposition 23 | Adding a row with a run | [`MainResults.append_row`](../lean/IsoStrip/MainResults.lean), [`Remarks.append_run`](../lean/IsoStrip/Growth/Remarks.lean) |  |
| Proposition 24 | Triangles of type (α) alone allow a large excess | [`Remarks.alpha_excess_eventually`](../lean/IsoStrip/Growth/Remarks.lean) | Behrend's bound is taken from Mathlib |
| Section 6.2, upper bound | E(k) ≤ exp(O((log k)⁹)) | [`MainResults.upper_bound`](../lean/IsoStrip/MainResults.lean), [`Upper.upper`](../lean/IsoStrip/Growth/Upper.lean) | **conditional**: the theorem of Kelley–Meka and Bloom–Sisask is a hypothesis, because it is not in Mathlib |
| Section 2, observation | Largest excess with type (α) alone: 10 for three rows, 18 for four | – | [`alpha_only.cpp`](../programs/alpha_only.cpp); nothing depends on it |
| Section 6.2, observation | One run and two end blocks give at most 3, 4, 4 for k = 6, 7, 8 | – | [`end_blocks.cpp`](../programs/end_blocks.cpp); nothing depends on it |
