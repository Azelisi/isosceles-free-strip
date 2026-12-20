import IsoStrip.Elementary

/-!
# Full column lemma (lem:fullcol)

Four rows. If column `x` of the strip `[1,n] × [0,3]` is full, then `|S| ≤ n + 2`, and
`|S| ≤ n + 1` when `1 < x < n`. The paper assumes `n ≥ 4`; the proof only needs `n ≥ 2`.
-/

namespace IsoStrip

/-- One side of the full column, abstractly: `g i` is the number of points in the column at
distance `i`. -/
lemma one_side (g : ℕ → ℤ) (m : ℕ) (hm : 1 ≤ m)
    (hg : ∀ i, 1 ≤ i → 0 ≤ g i ∧ g i ≤ 2)
    (hnear : ∀ i, 1 ≤ i → i ≤ 3 → g i = 0)
    (hjump : ∀ i, 1 ≤ i → g i = 2 → g (i + 3) = 0)
    (hthree : ∀ i, 1 ≤ i → ¬ (g i = 2 ∧ g (i + 1) = 2 ∧ g (i + 2) = 2)) :
    ∑ i ∈ Finset.range m, g (i + 1) ≤ (m : ℤ) - 1 := by
  by_cases hm3 : m ≤ 3
  · have : ∑ i ∈ Finset.range m, g (i + 1) = 0 :=
      Finset.sum_eq_zero fun i hi => hnear _ (by omega) (by simp at hi; omega)
    rw [this]; omega
  rw [not_le] at hm3
  let dbl : ℕ → ℤ := fun i => if g i = 2 then 1 else 0
  have key : ∀ j, 3 ≤ j → j ≤ m →
      ∑ i ∈ Finset.range j, g (i + 1) - j - (dbl j + dbl (j - 1) + dbl (j - 2)) ≤ -3 := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      intro _
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, dbl]
      rw [hnear 1 le_rfl (by norm_num), hnear 2 (by norm_num) (by norm_num),
        hnear 3 (by norm_num) le_rfl]
      norm_num
    | succ j hj ih =>
      intro hjm
      have ih := ih (by omega)
      rw [Finset.sum_range_succ]
      have e1 : j + 1 - 1 = j := by omega
      have e2 : j + 1 - 2 = j - 1 := by omega
      rw [e1, e2]
      have hgj := hg (j + 1) (by omega)
      by_cases h2 : g (j - 2) = 2
      · have h0 := hjump (j - 2) (by omega) h2
        rw [show j - 2 + 3 = j + 1 by omega] at h0
        simp only [dbl, h0, h2] at ih ⊢
        norm_num at ih ⊢
        linarith
      · simp only [dbl, h2] at ih ⊢
        push_cast at ih ⊢
        split_ifs at ih ⊢ <;> omega
  have hk := key m (by omega) le_rfl
  have hw : dbl m + dbl (m - 1) + dbl (m - 2) ≤ 2 := by
    have := hthree (m - 2) (by omega)
    rw [show m - 2 + 1 = m - 1 by omega, show m - 2 + 2 = m by omega] at this
    simp only [dbl]
    split_ifs <;> simp_all
  linarith

section
variable {S : Finset Pt} {n x : ℤ}

lemma apex_false (hS : IsoFree (S : Set Pt)) {A B C : Pt} (hA : A ∈ S) (hB : B ∈ S) (hC : C ∈ S)
    (hc : cross A B C ≠ 0) (hd : d2 A B = d2 A C) : False :=
  not_isIso_of_apex hS hA hB hC hc hd

variable (hS : IsoFree (S : Set Pt))
  (hfull : ∀ y, 0 ≤ y → y < 4 → (x, y) ∈ S)
include hS hfull

/-- Outside column `x` only rows `0` and `3` are used (`lem:vpair`). -/
lemma fc_rows (hstrip : ∀ P ∈ S, InStrip n 4 P) {c y : ℤ} (hc : c ≠ x) (h : (c, y) ∈ S) :
    y = 0 ∨ y = 3 := by
  obtain ⟨-, -, h0, h4⟩ := hstrip _ h
  have hx : ∀ y, 0 ≤ y → y < 4 → (x, y) ∈ (S : Set Pt) := hfull
  by_contra hy
  have : y = 1 ∨ y = 2 := by omega
  rcases this with rfl | rfl
  · exact hc (vpair (m := 1) (h := 1) hS le_rfl (hx _ (by norm_num) (by norm_num))
      (hx _ (by norm_num) (by norm_num)) h)
  · exact hc (vpair (m := 2) (h := 1) hS le_rfl (hx _ (by norm_num) (by norm_num))
      (hx _ (by norm_num) (by norm_num)) h)

/-- Columns at distance `1, 2, 3` from the full column are empty. -/
lemma fc_near {c : ℤ} (h1 : 1 ≤ |c - x|) (h3 : |c - x| ≤ 3) : (c, 0) ∉ S ∧ (c, 3) ∉ S := by
  set d := |c - x| with hd
  have hd2 : d ^ 2 = (c - x) ^ 2 := sq_abs _
  have hcx : c - x ≠ 0 := fun h => by rw [h] at hd; simp at hd; omega
  have hd0 : d ≠ 0 := by omega
  constructor
  · intro h
    refine apex_false hS (hfull 0 le_rfl (by norm_num)) h (hfull d (by omega) (by omega)) ?_ ?_
    · show (c - x) * (d - 0) - (0 - 0) * (x - x) ≠ 0
      rw [show (c - x) * (d - 0) - (0 - 0) * (x - x) = (c - x) * d by ring]
      exact mul_ne_zero hcx hd0
    · show (x - c) ^ 2 + (0 - 0) ^ 2 = (x - x) ^ 2 + (0 - d) ^ 2
      linear_combination -hd2
  · intro h
    refine apex_false hS (hfull 3 (by norm_num) (by norm_num)) h
      (hfull (3 - d) (by omega) (by omega)) ?_ ?_
    · show (c - x) * (3 - d - 3) - (3 - 3) * (x - x) ≠ 0
      rw [show (c - x) * (3 - d - 3) - (3 - 3) * (x - x) = -((c - x) * d) by ring]
      exact neg_ne_zero.mpr (mul_ne_zero hcx hd0)
    · show (x - c) ^ 2 + (3 - 3) ^ 2 = (x - x) ^ 2 + (3 - (3 - d)) ^ 2
      linear_combination -hd2

omit hfull in
/-- A double column `c` empties the columns `c ± 3`. -/
lemma fc_jump {c c' : ℤ} (h0 : (c, 0) ∈ S) (h3 : (c, 3) ∈ S) (hc : |c' - c| = 3) :
    (c', 0) ∉ S ∧ (c', 3) ∉ S := by
  have hsq : (c' - c) ^ 2 = 9 := by rw [← sq_abs, hc]; norm_num
  have hne : c' - c ≠ 0 := fun h => by rw [h] at hc; simp at hc
  constructor
  · intro h
    refine apex_false hS h0 h h3 ?_ ?_
    · show (c' - c) * (3 - 0) - (0 - 0) * (c - c) ≠ 0
      rw [show (c' - c) * (3 - 0) - (0 - 0) * (c - c) = 3 * (c' - c) by ring]
      exact mul_ne_zero (by norm_num) hne
    · show (c - c') ^ 2 + (0 - 0) ^ 2 = (c - c) ^ 2 + (0 - 3) ^ 2
      linear_combination hsq
  · intro h
    refine apex_false hS h3 h h0 ?_ ?_
    · show (c' - c) * (0 - 3) - (3 - 3) * (c - c) ≠ 0
      rw [show (c' - c) * (0 - 3) - (3 - 3) * (c - c) = -3 * (c' - c) by ring]
      exact mul_ne_zero (by norm_num) hne
    · show (c - c') ^ 2 + (3 - 3) ^ 2 = (c - c) ^ 2 + (3 - 0) ^ 2
      linear_combination hsq

omit hfull in
/-- Two double columns `a, a'` with midpoint `b`: the point `(b,3)` is missing (`lem:shadow`). -/
lemma fc_mid {a a' b : ℤ} (ha : (a, 0) ∈ S) (ha' : (a', 0) ∈ S) (hne : a ≠ a')
    (hb : a + a' = 2 * b) : (b, 3) ∉ S := fun h => by
  have := shadow (S := (S : Set Pt)) hS ha ha' hne hb h
  norm_num at this

/-- Number of points in column `c`. -/
def colCard (S : Finset Pt) (c : ℤ) : ℤ := ((S.filter (fun P => P.1 = c)).card : ℤ)

omit hS hfull in
lemma colCard_eq (hrows : ∀ y, (c, y) ∈ S → y = 0 ∨ y = 3) :
    colCard S c = (if (c, 0) ∈ S then 1 else 0) + (if (c, 3) ∈ S then 1 else 0) := by
  have : S.filter (fun P => P.1 = c) = ({(c, 0), (c, 3)} : Finset Pt).filter (· ∈ S) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨h, rfl⟩
      rcases hrows b h with rfl | rfl <;> simp [h]
    · rintro ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), h⟩ <;> exact ⟨h, rfl⟩
  unfold colCard
  rw [this, Finset.card_filter, Finset.sum_pair (by simp)]
  push_cast
  rfl

/-- One side of the full column, with direction `s = ±1`. -/
lemma fc_side (hstrip : ∀ P ∈ S, InStrip n 4 P) (s : ℤ) (hs : s = 1 ∨ s = -1) (m : ℕ) (hm : 1 ≤ m) :
    ∑ i ∈ Finset.range m, colCard S (x + s * ((i : ℤ) + 1)) ≤ (m : ℤ) - 1 := by
  have habs : ∀ i : ℤ, |x + s * i - x| = |i| := fun i => by
    rcases hs with rfl | rfl <;> simp
  have hrows : ∀ i : ℕ, 1 ≤ i → ∀ y, (x + s * i, y) ∈ S → y = 0 ∨ y = 3 := by
    intro i hi y h
    refine fc_rows hS hfull hstrip ?_ h
    rcases hs with rfl | rfl <;> omega
  have hcc := fun i hi => colCard_eq (S := S) (c := x + s * (i : ℕ)) (hrows i hi)
  have := one_side (fun i => colCard S (x + s * (i : ℕ))) m hm ?_ ?_ ?_ ?_
  · simpa using this
  · intro i hi
    simp only [hcc i hi]
    split_ifs <;> norm_num
  · intro i hi1 hi3
    have := fc_near hS hfull (c := x + s * (i : ℕ)) (by rw [habs]; simp; omega)
      (by rw [habs]; simp; omega)
    simp only [hcc i hi1, this.1, this.2, ite_false]; norm_num
  · intro i hi h2
    simp only [hcc i hi] at h2
    have h0 : (x + s * (i : ℕ), 0) ∈ S := by by_contra h; simp [h] at h2; split_ifs at h2 <;> omega
    have h3 : (x + s * (i : ℕ), 3) ∈ S := by by_contra h; simp [h] at h2; split_ifs at h2; omega
    have := fc_jump hS h0 h3 (c' := x + s * ((i + 3 : ℕ) : ℤ))
      (by push_cast; rcases hs with rfl | rfl <;> ring_nf <;> simp)
    simp only [hcc (i + 3) (by omega), this.1, this.2, ite_false]; norm_num
  · rintro i hi ⟨h1, h2, h3⟩
    simp only [hcc i hi, hcc (i + 2) (by omega)] at h1 h3
    simp only [hcc (i + 1) (by omega)] at h2
    have hp : ∀ j : ℕ, ((if (x + s * j, 0) ∈ S then (1 : ℤ) else 0) +
        (if (x + s * j, 3) ∈ S then 1 else 0) = 2) → (x + s * j, 0) ∈ S ∧ (x + s * j, 3) ∈ S := by
      intro j h
      by_cases a : (x + s * j, 0) ∈ S <;> by_cases b : (x + s * j, 3) ∈ S <;> simp_all
    obtain ⟨a0, -⟩ := hp i h1
    obtain ⟨b0, -⟩ := hp (i + 2) h3
    obtain ⟨-, m3⟩ := hp (i + 1) h2
    refine fc_mid hS a0 b0 ?_ ?_ m3
    · push_cast; rcases hs with rfl | rfl <;> omega
    · push_cast; ring

end

/-- `lem:fullcol` (for `n ≥ 2`; the paper states `n ≥ 4`). -/
theorem fullcol {S : Finset Pt} {n x : ℤ} (hn : 2 ≤ n)
    (hstrip : ∀ P ∈ S, InStrip n 4 P) (hS : IsoFree (S : Set Pt))
    (hx1 : 1 ≤ x) (hxn : x ≤ n) (hfull : ∀ y, 0 ≤ y → y < 4 → (x, y) ∈ S) :
    (S.card : ℤ) ≤ n + 2 ∧ (1 < x → x < n → (S.card : ℤ) ≤ n + 1) := by
  set a := (x - 1).toNat with ha
  set b := (n - x).toNat with hb
  let L : ℕ → ℤ := fun i => x + (-1) * ((i : ℤ) + 1)
  let R : ℕ → ℤ := fun i => x + 1 * ((i : ℤ) + 1)
  let t : Finset ℤ := (Finset.range a).image L ∪ ({x} ∪ (Finset.range b).image R)
  have hmaps : (S : Set Pt).MapsTo Prod.fst t := by
    intro P hP
    obtain ⟨h1, h2, -, -⟩ := hstrip P hP
    simp only [t, L, R, Finset.coe_union, Finset.coe_image, Finset.coe_range, Finset.coe_singleton,
      Set.mem_union, Set.mem_image, Set.mem_Iio, Set.mem_singleton_iff]
    rcases lt_trichotomy P.1 x with h | h | h
    · exact Or.inl ⟨(x - P.1 - 1).toNat, by omega, by omega⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨(P.1 - x - 1).toNat, by omega, by omega⟩)
  have hcard : (S.card : ℤ) = ∑ c ∈ t, colCard S c := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]; push_cast; rfl
  have hdisj1 : Disjoint ((Finset.range a).image L) ({x} ∪ (Finset.range b).image R) := by
    rw [Finset.disjoint_left]
    intro c hc hc'
    simp only [L, R, Finset.mem_image, Finset.mem_range, Finset.mem_union,
      Finset.mem_singleton] at hc hc'
    obtain ⟨i, -, rfl⟩ := hc
    rcases hc' with h | ⟨j, -, h⟩ <;> omega
  have hdisj2 : Disjoint ({x} : Finset ℤ) ((Finset.range b).image R) := by
    rw [Finset.disjoint_singleton_left]
    simp only [R, Finset.mem_image]
    rintro ⟨j, -, h⟩; omega
  have hinjL : Set.InjOn L (Finset.range a) := fun i _ j _ h => by simp only [L] at h; omega
  have hinjR : Set.InjOn R (Finset.range b) := fun i _ j _ h => by simp only [R] at h; omega
  rw [Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton,
    Finset.sum_image hinjL, Finset.sum_image hinjR] at hcard
  have hx : colCard S x ≤ 4 := by
    have hsub : S.filter (fun P => P.1 = x) ⊆ (Finset.Ico (0 : ℤ) 4).image (fun y => (x, y)) := by
      intro P hP
      rw [Finset.mem_filter] at hP
      obtain ⟨-, -, h0, h4⟩ := hstrip P hP.1
      rw [Finset.mem_image]
      exact ⟨P.2, Finset.mem_Ico.mpr ⟨h0, h4⟩, by ext <;> simp [hP.2]⟩
    have := (Finset.card_le_card hsub).trans Finset.card_image_le
    simp at this
    unfold colCard; exact_mod_cast this
  have sideL : ∀ m : ℕ, 1 ≤ m → ∑ i ∈ Finset.range m, colCard S (L i) ≤ (m : ℤ) - 1 :=
    fun m hm => fc_side hS hfull hstrip (-1) (Or.inr rfl) m hm
  have sideR : ∀ m : ℕ, 1 ≤ m → ∑ i ∈ Finset.range m, colCard S (R i) ≤ (m : ℤ) - 1 :=
    fun m hm => fc_side hS hfull hstrip 1 (Or.inl rfl) m hm
  have hab : (a : ℤ) + b = n - 1 := by omega
  rcases Nat.eq_zero_or_pos a with ha0 | ha0 <;> rcases Nat.eq_zero_or_pos b with hb0 | hb0
  · omega
  · have := sideR b hb0
    rw [ha0] at hcard; simp at hcard
    refine ⟨by omega, fun h1 _ => by omega⟩
  · have := sideL a ha0
    rw [hb0] at hcard; simp at hcard
    refine ⟨by omega, fun _ h2 => by omega⟩
  · have := sideL a ha0
    have := sideR b hb0
    refine ⟨by omega, fun _ _ => by omega⟩

end IsoStrip
