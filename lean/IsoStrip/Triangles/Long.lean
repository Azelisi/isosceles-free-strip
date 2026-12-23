import IsoStrip.Basic

/-!
# Long triangles (Paper A, Lemmas 15 and 18), for `k` rows

If `|AB| = |AC|`, the triangle is non-degenerate, all rows lie in `[0,k)`, and the horizontal
extent is larger than `(k-1)^2` (at least `(k-1)^2` when `k` is odd), then the triangle is of
type α (`B, C` in one row, `A` in their midpoint column) or β (`B, C` in one column, symmetric
about the row of `A`).
-/

namespace IsoStrip

/-- Horizontal extent of a triangle is at least `E`. -/
def ExtentGE (E : ℤ) (A B C : Pt) : Prop :=
  E ≤ |B.1 - A.1| ∨ E ≤ |C.1 - A.1| ∨ E ≤ |B.1 - C.1|

def TypeAlpha (A B C : Pt) : Prop := B.2 = C.2 ∧ B.1 + C.1 = 2 * A.1
def TypeBeta (A B C : Pt) : Prop := B.1 = C.1 ∧ B.2 + C.2 = 2 * A.2

lemma sum_le_of_sq_sub {α β D M : ℤ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hne : α ≠ β)
    (h : α ^ 2 - β ^ 2 = D) (hD : |D| ≤ M) : α + β ≤ M := by
  rcases abs_le.mp hD with ⟨h1, h2⟩
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · nlinarith
  · nlinarith

lemma sum_lt_of_sq_sub_even {α β D M : ℤ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hne : α ≠ β)
    (h : α ^ 2 - β ^ 2 = D) (hD : |D| ≤ M) (hM : Even M) : α + β < M := by
  have hle := sum_le_of_sq_sub hα hβ hne h hD
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  exfalso
  rcases abs_le.mp hD with ⟨h1, h2⟩
  have hD' : (α - β) * M = D := by rw [← h, ← heq]; ring
  have hpos : 1 ≤ M := by omega
  have hab1 : α - β ≤ 1 := by nlinarith
  have hab2 : -1 ≤ α - β := by nlinarith
  obtain ⟨r, hr⟩ := hM
  omega

/-- The algebraic core: with `a,b` horizontal and `u,v` vertical offsets of `B,C` from `A`. -/
lemma long_core {a b u v M : ℤ} (hu : u ^ 2 ≤ M) (hv : v ^ 2 ≤ M)
    (hd : a ^ 2 + u ^ 2 = b ^ 2 + v ^ 2) (hc : a * v - u * b ≠ 0) :
    (|a| + |b| ≤ M ∧ (Even M → |a| + |b| < M)) ∨ (a = -b ∧ u = v) ∨ (a = b ∧ u = -v) := by
  by_cases hab : |a| = |b|
  · right
    have ha2 : a ^ 2 = b ^ 2 := by rw [← sq_abs a, hab, sq_abs]
    have huv : u ^ 2 = v ^ 2 := by linarith
    rcases abs_eq_abs.mp hab with h1 | h1 <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp huv with h2 | h2 <;> subst h1 <;> subst h2
    · exact absurd (by ring) hc
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact absurd (by ring) hc
  · left
    have hD : |a| ^ 2 - |b| ^ 2 = v ^ 2 - u ^ 2 := by rw [sq_abs, sq_abs]; linarith
    have hDM : |v ^ 2 - u ^ 2| ≤ M := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg u, sq_nonneg v]
    exact ⟨sum_le_of_sq_sub (abs_nonneg _) (abs_nonneg _) hab hD hDM,
      fun hM => sum_lt_of_sq_sub_even (abs_nonneg _) (abs_nonneg _) hab hD hDM hM⟩

lemma row_sq_le {k y y' : ℤ} (hy : 0 ≤ y ∧ y < k) (hy' : 0 ≤ y' ∧ y' < k) :
    (y' - y) ^ 2 ≤ (k - 1) ^ 2 :=
  sq_le_sq' (by omega) (by omega)

lemma extent_le {a b E : ℤ} {A B C : Pt} (ha : a = B.1 - A.1) (hb : b = C.1 - A.1)
    (hE : ExtentGE E A B C) : E ≤ |a| + |b| := by
  have h3 : B.1 - C.1 = a - b := by omega
  rcases hE with h | h | h
  · rw [← ha] at h; linarith [abs_nonneg b]
  · rw [← hb] at h; linarith [abs_nonneg a]
  · rw [h3] at h; linarith [abs_sub a b]

/-- Any number of rows (Paper A, Lemma 18). -/
theorem long_triangle_gen {k E : ℤ} {A B C : Pt}
    (hA : 0 ≤ A.2 ∧ A.2 < k) (hB : 0 ≤ B.2 ∧ B.2 < k) (hC : 0 ≤ C.2 ∧ C.2 < k)
    (hc : cross A B C ≠ 0) (hd : d2 A B = d2 A C) (hext : ExtentGE E A B C)
    (hE : (k - 1) ^ 2 < E ∨ (Even ((k - 1) ^ 2) ∧ (k - 1) ^ 2 ≤ E)) :
    TypeAlpha A B C ∨ TypeBeta A B C := by
  obtain ⟨A1, A2⟩ := A; obtain ⟨B1, B2⟩ := B; obtain ⟨C1, C2⟩ := C
  simp only [d2, cross, TypeAlpha, TypeBeta] at *
  have hd' : (B1 - A1) ^ 2 + (B2 - A2) ^ 2 = (C1 - A1) ^ 2 + (C2 - A2) ^ 2 := by
    have e1 : (A1 - B1) ^ 2 = (B1 - A1) ^ 2 := by ring
    have e2 : (A2 - B2) ^ 2 = (B2 - A2) ^ 2 := by ring
    have e3 : (A1 - C1) ^ 2 = (C1 - A1) ^ 2 := by ring
    have e4 : (A2 - C2) ^ 2 = (C2 - A2) ^ 2 := by ring
    linarith
  have hext' := extent_le (a := B1 - A1) (b := C1 - A1) rfl rfl hext
  rcases long_core (row_sq_le hA hB) (row_sq_le hA hC) hd' hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exfalso
    rcases hE with hE | ⟨hev, hE⟩
    · linarith
    · linarith [h2 hev]
  · left; constructor <;> linarith
  · right; constructor <;> linarith

/-- Paper A, Lemma 15 as in the paper: four rows, extent at least `10`. -/
theorem long_triangle_four {A B C : Pt}
    (hA : 0 ≤ A.2 ∧ A.2 < 4) (hB : 0 ≤ B.2 ∧ B.2 < 4) (hC : 0 ≤ C.2 ∧ C.2 < 4)
    (hc : cross A B C ≠ 0) (hd : d2 A B = d2 A C) (hext : ExtentGE 10 A B C) :
    TypeAlpha A B C ∨ TypeBeta A B C :=
  long_triangle_gen hA hB hC hc hd hext (Or.inl (by norm_num))

/-- Five rows: extent at least `16` suffices. -/
theorem long_triangle_five {A B C : Pt}
    (hA : 0 ≤ A.2 ∧ A.2 < 5) (hB : 0 ≤ B.2 ∧ B.2 < 5) (hC : 0 ≤ C.2 ∧ C.2 < 5)
    (hc : cross A B C ≠ 0) (hd : d2 A B = d2 A C) (hext : ExtentGE 16 A B C) :
    TypeAlpha A B C ∨ TypeBeta A B C :=
  long_triangle_gen hA hB hC hc hd hext (Or.inr ⟨by decide, by norm_num⟩)

/-- Six rows: extent at least `26` suffices. -/
theorem long_triangle_six {A B C : Pt}
    (hA : 0 ≤ A.2 ∧ A.2 < 6) (hB : 0 ≤ B.2 ∧ B.2 < 6) (hC : 0 ≤ C.2 ∧ C.2 < 6)
    (hc : cross A B C ≠ 0) (hd : d2 A B = d2 A C) (hext : ExtentGE 26 A B C) :
    TypeAlpha A B C ∨ TypeBeta A B C :=
  long_triangle_gen hA hB hC hc hd hext (Or.inl (by norm_num))

/-- Sharpness for four rows: an isosceles triangle of extent `9` of neither type. -/
example : let A : Pt := (0, 0); let B : Pt := (5, 0); let C : Pt := (-4, 3)
    cross A B C ≠ 0 ∧ d2 A B = d2 A C ∧ ExtentGE 9 A B C ∧
      ¬ TypeAlpha A B C ∧ ¬ TypeBeta A B C := by
  simp only [cross, d2, ExtentGE, TypeAlpha, TypeBeta]; decide

/-- Sharpness for five rows: an isosceles triangle of extent `15` of neither type. -/
example : let A : Pt := (0, 0); let B : Pt := (8, 1); let C : Pt := (-7, 4)
    cross A B C ≠ 0 ∧ d2 A B = d2 A C ∧ ExtentGE 15 A B C ∧
      ¬ TypeAlpha A B C ∧ ¬ TypeBeta A B C := by
  simp only [cross, d2, ExtentGE, TypeAlpha, TypeBeta]; decide

end IsoStrip
