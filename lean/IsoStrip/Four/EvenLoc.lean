import IsoStrip.Four.Even

/-!
# Four rows, even `n ≥ 14`: the listed words are extremal

An isosceles triangle of a word has its other two columns at the same distance from the column of the apex,
or all columns within `5` of it. The second case is checked by the kernel for runs of at most `12` columns;
longer runs reduce to this by deleting a column.
-/

namespace IsoStrip
namespace Four

def prs : List (ℕ × ℕ) := [(0, 1), (0, 9), (1, 0), (1, 10), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (3, 2), (3, 4), (3, 5), 
(3, 6), (3, 8), (4, 2), (4, 3), (4, 5), (4, 7), (4, 8), (5, 2), (5, 3), (5, 4), (5, 6), (5, 7), (5, 
8), (6, 2), (6, 3), (6, 5), (6, 7), (6, 8), (7, 2), (7, 4), (7, 5), (7, 6), (7, 8), (8, 3), (8, 4), 
(8, 5), (8, 6), (8, 7), (9, 0), (9, 10), (10, 1), (10, 9)]

/-- Points of the columns `m0`, `m1`, `m2` with `m0` at the apex; `e`, `f` are the distances plus `5`. -/
def clash (m0 m1 m2 e f : ℕ) : Bool :=
  (List.range 4).any fun y => m0.testBit y && (List.range 4).any fun y1 => m1.testBit y1 &&
    (List.range 4).any fun y2 => m2.testBit y2 && sqd e 5 + sqd y1 y == sqd f 5 + sqd y2 y

def locK (h r s h' a b : ℕ) : Bool :=
  (List.range (a + b + 3)).all fun x => prs.all fun p =>
    !clash (wm h r s h' a b x) (wm h r s h' a b (x + p.1 - 5)) (wm h r s h' a b (x + p.2 - 5)) p.1 p.2

theorem one_ok : (oneRun.all fun t => locK t.1 t.2.1 t.2.1 t.2.2 0 12) = true := by decide +kernel

def twoK (h r s h' lo hi : ℕ) : Bool := (List.range 13).all fun a => (List.range 13).all fun b =>
  !(decide (lo ≤ a) && decide (a < hi) && decide (12 ≤ a + b) && twoRun h r s h' a b) || locK h r s h' a b

theorem two1 : twoK 3 4 8 3 0 13 = true := by decide +kernel
theorem two2 : twoK 12 2 1 12 0 13 = true := by decide +kernel
theorem two3 : twoK 3 8 4 3 0 13 = true := by decide +kernel
theorem two4 : twoK 12 1 2 12 0 13 = true := by decide +kernel
theorem two5 : twoK 9 2 4 9 0 9 = true := by decide +kernel
theorem two6 : twoK 9 2 4 9 9 13 = true := by decide +kernel
theorem two7 : twoK 9 4 2 9 0 9 = true := by decide +kernel
theorem two8 : twoK 9 4 2 9 9 13 = true := by decide +kernel

lemma of_twoK {h r s h' a b lo hi : ℕ} (hk : twoK h r s h' lo hi = true) (h1 : lo ≤ a) (h2 : a < hi) (ha : a < 13)
    (hb : b < 13) (hab : 12 ≤ a + b) (ht : twoRun h r s h' a b = true) : locK h r s h' a b = true := by
  have h3 := List.all_eq_true.1 (List.all_eq_true.1 hk a (List.mem_range.2 ha)) b (List.mem_range.2 hb)
  simpa [h1, h2, hab, ht] using h3

theorem prs_spec : ∀ e f : Fin 11, ∀ y y1 y2 : Fin 4, sqd e 5 ≠ sqd f 5 →
    sqd e 5 + sqd y1 y = sqd f 5 + sqd y2 y → (e.1, f.1) ∈ prs := by decide +kernel

end Four
end IsoStrip
