# Paper A: Isosceles-free subsets of grids with few rows

Where every numbered statement is verified. The names link to the file with the theorem; the namespace `IsoStrip` is omitted. `MainResults.…` is a restatement with as few
definitions as possible, so start there. `lean/Axioms.lean` prints the axioms of every name in this table, and `python check.py names`
checks that the table, the files and `Axioms.lean` agree.

| Paper | Statement | Lean | Remarks |
|---|---|---|---|
| Theorem 1 | Wu's conjecture for three rows: for n ≥ 5, T(n,3) is n + 2 for even n and n + 1 for odd n | [`MainResults.three_rows`](../lean/IsoStrip/MainResults.lean), [`Three.wu`](../lean/IsoStrip/Three/Odd.lean) |  |
| Theorem 2 | T(n,4) for every n | [`MainResults.four_rows`](../lean/IsoStrip/MainResults.lean), [`Four.T4_eq`](../lean/IsoStrip/Four/Small.lean) |  |
| Lemma 3 | List of small isosceles triangles | [`types_I`](../lean/IsoStrip/Triangles/Types.lean), [`types_II_a`](../lean/IsoStrip/Triangles/Types.lean), [`types_II_b`](../lean/IsoStrip/Triangles/Types.lean), [`types_III_a`](../lean/IsoStrip/Triangles/Types.lean), [`types_III_b`](../lean/IsoStrip/Triangles/Types.lean), [`types_IV`](../lean/IsoStrip/Triangles/Types.lean), [`types_V_a`](../lean/IsoStrip/Triangles/Types.lean), [`types_V_b`](../lean/IsoStrip/Triangles/Types.lean) |  |
| Theorem 4, Remark 5 | T(n,2) = n for n ≥ 4 | [`MainResults.two_rows`](../lean/IsoStrip/MainResults.lean), [`Three.two_rows`](../lean/IsoStrip/Two/Main.lean) | Lean follows Remark 5 |
| Theorem 6 | T(n,3) ≤ n + 2 | [`Three.card_le`](../lean/IsoStrip/Three/Upper.lean) |  |
| Corollary 7 | T(n,3) = n + 2 for even n ≥ 6 | [`Three.wu_even`](../lean/IsoStrip/Three/Lower.lean) |  |
| Theorem 8 | T(n,3) ≤ n + 1 for odd n ≥ 3 | [`Three.card_le_odd`](../lean/IsoStrip/Three/Odd.lean) | equality for odd n ≥ 5: [`Three.wu_odd`](../lean/IsoStrip/Three/Odd.lean) |
| Lemma 9, Remark 11 | The first L columns follow one of finitely many patterns | [`Three.Inv`](../lean/IsoStrip/Three/Odd.lean), [`Three.inv_step`](../lean/IsoStrip/Three/Odd.lean) |  |
| Corollary 10 | The two extremal sets for three rows, even n ≥ 8 | [`MainResults.three_rows_extremal`](../lean/IsoStrip/MainResults.lean), [`Three.extremal_even`](../lean/IsoStrip/Three/Extremal.lean) |  |
| Theorem 12 | T(n,4) ≤ n + 2 for n ≥ 2 | [`Four.card_le`](../lean/IsoStrip/Four/Main.lean) |  |
| Theorem 13 | T(n,4) ≤ n + 1 for n = 11 and for odd n ≥ 15 | [`Four.card_le_odd`](../lean/IsoStrip/Four/Odd.lean), [`Four.card_le_eleven`](../lean/IsoStrip/Four/Small.lean) |  |
| Theorem 14 | For even n ≥ 14 exactly 2n + 16 sets have n + 2 points, and their list | [`MainResults.four_rows_extremal`](../lean/IsoStrip/MainResults.lean), [`MainResults.four_rows_extremal_list`](../lean/IsoStrip/MainResults.lean), [`Four.extremal`](../lean/IsoStrip/Four/EvenSets.lean), [`Four.extremal_card`](../lean/IsoStrip/Four/EvenSets.lean) |  |
| Lemma 15 | Long triangles, four rows | [`long_triangle_four`](../lean/IsoStrip/Triangles/Long.lean) |  |
| Proposition 16 | Finite list of shapes in the search for four rows | [`Four.shapes0_ok`](../lean/IsoStrip/Four/OddCert.lean), [`Four.shapes1_ok`](../lean/IsoStrip/Four/OddCert.lean), [`Four.explore_root`](../lean/IsoStrip/Four/OddCert.lean), [`Four.shapesE0_ok`](../lean/IsoStrip/Four/EvenCert.lean), [`Four.shapesE1_ok`](../lean/IsoStrip/Four/EvenCert.lean), [`Four.exploreE_root`](../lean/IsoStrip/Four/EvenCert.lean) | the lists are in `OddData.lean` and `EvenData.lean` |
| Theorem 17 | T(n,5) for every n | [`MainResults.five_rows`](../lean/IsoStrip/MainResults.lean), [`Five.T5_eq`](../lean/IsoStrip/Five/Main.lean), [`Five.five_eq`](../lean/IsoStrip/Five/Main.lean) |  |
| Lemma 18 | Long triangles, k rows | [`long_triangle_gen`](../lean/IsoStrip/Triangles/Long.lean) | that the bounds are attained is checked by hand for k = 4, 5, 6 |
| Lemma 19 | Five rows: the first clean column | [`Five.first_clean`](../lean/IsoStrip/Five/Far.lean) |  |
| Lemma 20 | Five rows: transitions between clean columns | [`Five.loc`](../lean/IsoStrip/Five/Far.lean) |  |
| Lemma 21 | Five rows: leaving the first run | [`Five.dep`](../lean/IsoStrip/Five/Far.lean) |  |
| Theorem 22 | T(n,6) for every n | – | **not in Lean**; [programs](programs.md#six-rows) |
| Remark 23 | Two counterexamples to Wu's Conjecture 1 | – | [`explicit_sets.cpp`](../programs/explicit_sets.cpp) |
| Lemma 24 | Six rows: the ends of a set | – | [`ends_and_transitions.cpp`](../programs/six-rows/ends_and_transitions.cpp) |
| Lemma 25 | Six rows: transitions between clean columns | – | [`ends_and_transitions.cpp`](../programs/six-rows/ends_and_transitions.cpp) |
| Lemma 26 | Six rows: the excess does not increase | – | proof in the paper, from Lemmas 24 and 25 |

Everything except Theorem 22 for six rows (with Lemmas 24–26) and the two sets of Remark 23 is verified in Lean. The
numbers of extremal sets for five rows at the end of Section 7 are results of a program, and nothing depends on them.
The computations of Section 9 are described in [programs.md](programs.md).
