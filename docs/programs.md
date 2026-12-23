# The programs

All programs are single C++17 files without dependencies, except where Python is noted. `python check.py` compiles and runs them and
compares the output with the values below. To run one by hand:

```
g++ -O2 -std=c++17 -static -o exact_values programs/exact_values.cpp
./exact_values 4 40
```

(On macOS leave out `-static`. Under MinGW do not use `-march=native`.)

## Few rows (Paper A)

| Program | What it does | Try | Result |
|---|---|---|---|
| [`exact_values.cpp`](../programs/exact_values.cpp) | T(n,k) for n = 1, …, N by branch and bound; with a third number m it also lists all optimal sets for n ≥ m | `exact_values 3 61` | the values of Theorem 1 |
| | | `exact_values 4 63` | the values of Theorem 2 |
| | | `exact_values 5 204` | the values of Theorem 17 |
| | | `exact_values 6 75` | the values of Theorem 22; **the proof for six rows uses this for n ≤ 75** |
| | | `exact_values 4 256 22 four-rows` | 2n + 16 optimal sets for even n (Theorem 14) |
| | | `exact_values 5 60 26` | the numbers of optimal sets at the end of Section 7 |
| [`exact_values_check.py`](../programs/exact_values_check.py) | an independent program for the same values, in Python | `exact_values_check.py 4 63` | the same values |
| [`explicit_sets.cpp`](../programs/explicit_sets.cpp) | tests explicit sets, triple by triple: the two counterexamples to Wu's Conjecture 1 (Remark 23), the lower bound for six rows, and the sets of Paper B, Theorem 18 | `explicit_sets` | `all sets are isosceles-free` |

## Six rows

T(n,6) = n + 3 for n ≥ 35 is the only main theorem that rests on programs instead of Lean. For n ≤ 75 it is `exact_values 6 75`. For
n ≥ 76 (Paper A, Section 8.1) a set with n + 4 points is cut at its *clean* columns, which end six columns with one point each, all in
one row. The programs are in [`programs/six-rows`](../programs/six-rows) and are run in this order, in one folder:

| Program | What it does | Result |
|---|---|---|
| [`ends_and_transitions.cpp`](../programs/six-rows/ends_and_transitions.cpp) | lists all ends up to the first clean column (Lemma 24) and all pieces between two clean columns (Lemma 25); writes `ends.txt` and `transitions.txt` | 11,792 ends (11,414 with excess 1, 372 with 2, 6 with 3); no transition increases the excess |
| [`check_ends_and_transitions.cpp`](../programs/six-rows/check_ends_and_transitions.cpp) `ends` or `transitions` | the same lists by an independent program that tests every triple | the same words and the same numbers of nodes |
| [`join_all_lengths.cpp`](../programs/six-rows/join_all_lengths.cpp) `35` | joins two ends with runs of variable length, for all n ≥ 35 at once | no set with n + 4 points |
| the same with `1` | control: all n | sets with n + 4 points exactly for n = 18, 20, 24, 26, 34 |
| [`join_given_lengths.cpp`](../programs/six-rows/join_given_lengths.cpp) `120` | the same with explicit lengths, for n ≤ 120 | the same n and the same numbers of sets |

Two headers are shared: [`six_rows.h`](../programs/six-rows/six_rows.h) (columns, words, the text files) and
[`board.h`](../programs/six-rows/board.h) (which cells are closed by the points placed so far). The independent check uses neither of them.

## Any number of rows

These belong to Paper B.

| Program | What it does | Result |
|---|---|---|
| [`long_blocks.cpp`](../programs/long_blocks.cpp) `k` | the number L_k of Proposition 22: the longest isosceles-free word with one point per column and neighbouring columns in different rows | 2, 3, 6, 10, 11, 23, 40, 57, 70, 70 for k = 2, …, 11 |
| [`long_blocks_check.cpp`](../programs/long_blocks_check.cpp) `k` | the same by an independent program | the same values |
| [`alpha_only.cpp`](../programs/alpha_only.cpp) `k N` | the largest excess for n ≤ N if only triangles of type (α) are forbidden (remark in Section 2) | `3 29`: 10; `4 18`: 18; both at n = 14 |
| [`end_blocks.cpp`](../programs/end_blocks.cpp) `k W` | the largest excess of sets with one run and two end blocks of width at most W (remark in Section 6.2) | `6 8`: 3; `7 8`: 4; `8 6`: 4 |
