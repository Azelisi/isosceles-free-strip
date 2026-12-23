import IsoStrip.Triangles.Long
import IsoStrip.Four.Main
import IsoStrip.Five.Basics

/-! # Five rows: sets of `n + g n` points, and the passage from columns to sets of points -/

namespace IsoStrip
namespace Five

section
variable (S : Finset Pt)

/-- The rows of `S` in column `x`. -/
def mask (x : ℕ) : ℕ :=
  (if ((x : ℤ), (0 : ℤ)) ∈ S then 1 else 0) + (if ((x : ℤ), (1 : ℤ)) ∈ S then 2 else 0) +
    (if ((x : ℤ), (2 : ℤ)) ∈ S then 4 else 0) + (if ((x : ℤ), (3 : ℤ)) ∈ S then 8 else 0) +
    (if ((x : ℤ), (4 : ℤ)) ∈ S then 16 else 0)

lemma mask_lt (x : ℕ) : mask S x < 32 := by unfold mask; split_ifs <;> norm_num

lemma mask_bit (x : ℕ) {y : ℕ} (hy : y < 5) : (mask S x).testBit y = true ↔ ((x : ℤ), (y : ℤ)) ∈ S := by
  unfold mask
  interval_cases y <;> by_cases h0 : (((x : ℤ), 0) : Pt) ∈ S <;> by_cases h1 : (((x : ℤ), 1) : Pt) ∈ S <;>
    by_cases h2 : (((x : ℤ), 2) : Pt) ∈ S <;> by_cases h3 : (((x : ℤ), 3) : Pt) ∈ S <;>
    by_cases h4 : (((x : ℤ), 4) : Pt) ∈ S <;> simp [h0, h1, h2, h3, h4] <;> decide

lemma pop_mask (x : ℕ) : pop (mask S x) = ((Finset.range 5).filter fun y : ℕ => ((x : ℤ), (y : ℤ)) ∈ S).card := by
  have e : Finset.range 5 = {0, 1, 2, 3, 4} := by decide
  have b := fun y hy => mask_bit S x (y := y) hy
  have t : ∀ y < 5, ((mask S x).testBit y).toNat = if ((x : ℤ), (y : ℤ)) ∈ S then 1 else 0 := by
    intro y hy
    by_cases h : ((x : ℤ), (y : ℤ)) ∈ S
    · rw [(b y hy).2 h, if_pos h]; rfl
    · rw [if_neg h]
      cases hb : (mask S x).testBit y
      · rfl
      · exact absurd ((b y hy).1 hb) h
  rw [Finset.card_filter, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
  unfold pop
  rw [t 0 (by norm_num), t 1 (by norm_num), t 2 (by norm_num), t 3 (by norm_num), t 4 (by norm_num)]

lemma cnt_mask (n : ℕ) : cnt (mask S) n = ((Finset.Icc 1 n ×ˢ Finset.range 5).filter fun p : ℕ × ℕ =>
    ((p.1 : ℤ), (p.2 : ℤ)) ∈ S).card := by
  induction n with
  | zero => simp [cnt]
  | succ n ih =>
    have e : (Finset.Icc 1 (n + 1) ×ˢ Finset.range 5).filter (fun p : ℕ × ℕ => ((p.1 : ℤ), (p.2 : ℤ)) ∈ S) =
        (Finset.Icc 1 n ×ˢ Finset.range 5).filter (fun p : ℕ × ℕ => ((p.1 : ℤ), (p.2 : ℤ)) ∈ S) ∪
        ((Finset.range 5).filter fun y : ℕ => (((n + 1 : ℕ) : ℤ), (y : ℤ)) ∈ S).image (fun y => (n + 1, y)) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range, Finset.mem_union,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
        rcases Nat.lt_or_ge n x with h | h
        · obtain rfl : x = n + 1 := by omega
          exact Or.inr ⟨y, ⟨h3, h4⟩, rfl, rfl⟩
        · exact Or.inl ⟨⟨⟨h1, h⟩, h3⟩, h4⟩
      · rintro (⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ | ⟨y', ⟨h3, h4⟩, rfl, rfl⟩)
        · exact ⟨⟨⟨h1, by omega⟩, h3⟩, h4⟩
        · exact ⟨⟨⟨by omega, le_rfl⟩, h3⟩, h4⟩
    rw [e, Finset.card_union_of_disjoint, ← ih, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2),
      ← pop_mask]
    · rfl
    · rw [Finset.disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_image, Prod.mk.injEq] at h1 h2
      obtain ⟨_, _, h, _⟩ := h2
      omega

lemma card_eq_cnt {n : ℕ} (hs : ∀ P ∈ S, InStrip (n : ℤ) 5 P) : S.card = cnt (mask S) n := by
  rw [cnt_mask]
  symm
  refine Finset.card_bij (fun p _ => ((p.1 : ℤ), (p.2 : ℤ))) ?_ ?_ ?_
  · intro p hp; exact (Finset.mem_filter.1 hp).2
  · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ h
    simp only [Prod.mk.injEq] at h ⊢; omega
  · rintro ⟨x, y⟩ hP
    have := hs _ hP
    simp only [InStrip] at this
    refine ⟨(x.toNat, y.toNat), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
      rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
      exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, hP⟩
    · simp only [Prod.mk.injEq]; omega

lemma good_mask {n : ℕ} (hf : IsoFree (S : Set Pt)) : Good (mask S) n :=
  ⟨mask_lt S, fun _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 e1 e2 e3 =>
    hf _ ((mask_bit S _ h1).1 e1) _ ((mask_bit S _ h2).1 e2) _ ((mask_bit S _ h3).1 e3)⟩

end

/-- The points of the columns `f 1, …, f n`. -/
def ofCols (f : ℕ → ℕ) (n : ℕ) : Finset Pt :=
  ((Finset.Icc 1 n ×ˢ Finset.range 5).filter fun p : ℕ × ℕ => (f p.1).testBit p.2 = true).image
    fun p => ((p.1 : ℤ), (p.2 : ℤ))

lemma mem_ofCols {f : ℕ → ℕ} {n : ℕ} {P : Pt} : P ∈ ofCols f n ↔
    ∃ x y : ℕ, 1 ≤ x ∧ x ≤ n ∧ y < 5 ∧ (f x).testBit y = true ∧ P = ((x : ℤ), (y : ℤ)) := by
  simp only [ofCols, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨x, y, ⟨⟨⟨a, b⟩, c⟩, d⟩, rfl⟩; exact ⟨x, y, a, b, c, d, rfl⟩
  · rintro ⟨x, y, a, b, c, d, rfl⟩; exact ⟨x, y, ⟨⟨⟨a, b⟩, c⟩, d⟩, rfl⟩

lemma cnt_congr {f h : ℕ → ℕ} : ∀ n, (∀ x, 1 ≤ x → x ≤ n → f x = h x) → cnt f n = cnt h n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih => intro H; simp only [cnt]; rw [ih fun x a b => H x a (by omega), H (n + 1) (by omega) le_rfl]

lemma exists_of_good {f : ℕ → ℕ} {n : ℕ} (hf : Good f n) :
    ∃ S : Finset Pt, (∀ P ∈ S, InStrip (n : ℤ) 5 P) ∧ IsoFree (S : Set Pt) ∧ S.card = cnt f n := by
  have hs : ∀ P ∈ ofCols f n, InStrip (n : ℤ) 5 P := by
    intro P hP
    obtain ⟨x, y, a, b, c, -, rfl⟩ := mem_ofCols.1 hP
    simp only [InStrip]; omega
  refine ⟨ofCols f n, hs, ?_, ?_⟩
  · intro A hA B hB C hC
    obtain ⟨x₁, y₁, a1, b1, c1, d1, rfl⟩ := mem_ofCols.1 hA
    obtain ⟨x₂, y₂, a2, b2, c2, d2, rfl⟩ := mem_ofCols.1 hB
    obtain ⟨x₃, y₃, a3, b3, c3, d3, rfl⟩ := mem_ofCols.1 hC
    exact hf.free _ _ _ _ _ _ a1 b1 a2 b2 a3 b3 c1 c2 c3 d1 d2 d3
  · rw [card_eq_cnt _ hs]
    refine cnt_congr n fun x h1 h2 => Nat.eq_of_testBit_eq fun y => ?_
    rcases Nat.lt_or_ge y 5 with hy | hy
    · rw [Bool.eq_iff_iff, mask_bit _ x hy, mem_ofCols]
      constructor
      · rintro ⟨x', y', -, -, -, d, e⟩
        simp only [Prod.mk.injEq, Nat.cast_inj] at e
        rw [e.1, e.2]; exact d
      · intro d; exact ⟨x, y, h1, h2, hy, d, rfl⟩
    · have p : ∀ m < 32, m.testBit y = false := fun m hm =>
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) hy : 2 ^ 5 ≤ 2 ^ y))
      rw [p _ (mask_lt _ x), p _ (hf.lt x)]

/-! ## Finite words -/

def ptsL (l : List ℕ) : List (ℕ × ℕ) :=
  (List.range l.length).flatMap fun i => ((List.range 5).filter fun y => (l.getD i 0).testBit y).map fun y => (i + 1, y)

def goodL (l : List ℕ) : Bool :=
  l.all (fun m => decide (m < 32)) && (ptsL l).all fun p => (ptsL l).all fun q => (ptsL l).all fun r =>
    !decide (IsIso ((p.1 : ℤ), (p.2 : ℤ)) (q.1, q.2) (r.1, r.2))

def word (l : List ℕ) (x : ℕ) : ℕ := l.getD (x - 1) 0

lemma good_word {l : List ℕ} (h : goodL l = true) : Good (word l) l.length := by
  unfold goodL at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun x => ?_, fun x₁ x₂ x₃ y₁ y₂ y₃ a1 b1 a2 b2 a3 b3 c1 c2 c3 d1 d2 d3 => ?_⟩
  · unfold word
    rw [List.getD_eq_getElem?_getD]
    cases hh : l[x - 1]? with
    | none => simp
    | some m => exact h1 m (List.mem_of_getElem? hh)
  · have m : ∀ x y : ℕ, 1 ≤ x → x ≤ l.length → y < 5 → (word l x).testBit y = true → (x, y) ∈ ptsL l := by
      intro x y a b c d
      simp only [ptsL, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, Prod.mk.injEq]
      exact ⟨x - 1, by omega, y, ⟨c, d⟩, by omega, rfl⟩
    exact h2 _ (m _ _ a1 b1 c1 d1) _ (m _ _ a2 b2 c2 d2) _ (m _ _ a3 b3 c3 d3)

/-- Words with `n + g n` points, `n = 1, …, 21`. -/
def small : List (List ℕ) := [
  [31],
  [31, 0],
  [30, 1, 1],
  [30, 1, 1, 1],
  [30, 1, 1, 1, 1],
  [30, 1, 1, 1, 1, 1],
  [30, 1, 1, 1, 1, 1, 1],
  [25, 2, 2, 2, 2, 2, 2, 25],
  [30, 1, 1, 0, 0, 1, 18, 18, 1],
  [25, 2, 2, 2, 2, 2, 2, 2, 2, 25],
  [25, 2, 2, 2, 2, 2, 2, 2, 2, 25, 0],
  [27, 0, 17, 0, 0, 8, 8, 8, 8, 8, 8, 19],
  [30, 1, 1, 1, 1, 1, 0, 3, 0, 2, 0, 18, 16],
  [25, 2, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 25],
  [28, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1],
  [28, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 16],
  [22, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 22],
  [30, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 18],
  [25, 2, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2, 2, 2, 2, 2, 25],
  [28, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4],
  [22, 1, 1, 1, 1, 1, 1, 22, 0, 0, 0, 0, 0, 22, 1, 1, 1, 1, 1, 1, 22]]

set_option maxRecDepth 100000 in
lemma small_ok : ∀ n < 21, goodL (small.getD n []) = true ∧ (small.getD n []).length = n + 1 ∧
    cnt (word (small.getD n [])) (n + 1) = n + 1 + g (n + 1) := by decide +kernel

/-! ## Odd `n ≥ 23`: the word `0 {1,4} 2ᵃ 3⁶ {1,4}` -/

def fo (n x : ℕ) : ℕ := if x = 1 then 1 else if x = 2 ∨ x = n then 18 else if x + 7 ≤ n then 4 else 8

lemma fo_bit {n x y : ℕ} (hn : 15 ≤ n) (h1 : 1 ≤ x) (h2 : x ≤ n) (hy : y < 5) (h : (fo n x).testBit y = true) :
    (x = 1 ∧ y = 0) ∨ (x = 2 ∧ (y = 1 ∨ y = 4)) ∨ (x = n ∧ (y = 1 ∨ y = 4)) ∨ (3 ≤ x ∧ x + 7 ≤ n ∧ y = 2) ∨
      (n ≤ x + 6 ∧ x < n ∧ y = 3) := by
  unfold fo at h
  split_ifs at h with a b c <;> interval_cases y <;> simp_all (config := { decide := true }) <;> omega

lemma cnt_fo {n : ℕ} (hn : 15 ≤ n) : cnt (fo n) n = n + 2 := by
  have p1 : pop 1 = 1 := by decide
  have p4 : pop 4 = 1 := by decide
  have p8 : pop 8 = 1 := by decide
  have p18 : pop 18 = 2 := by decide
  have : ∀ x, 2 ≤ x → x < n → cnt (fo n) x = x + 1 := by
    intro x hx
    induction x, hx using Nat.le_induction with
    | base => intro _; simp [cnt, fo, p1, p18]
    | succ x hx ih =>
      intro h
      simp only [cnt]
      rw [ih (by omega)]
      unfold fo
      rw [if_neg (by omega), if_neg (by omega)]
      split_ifs <;> simp [p4, p8]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [cnt]
  rw [this m (by omega) (by omega)]
  have : fo (m + 1) (m + 1) = 18 := by unfold fo; rw [if_neg (by omega), if_pos (Or.inr rfl)]
  rw [this, p18]

set_option maxRecDepth 100000 in
lemma fo_fin : ∀ n ∈ [23, 25, 27, 29, 31], goodL ((List.range n).map fun i => fo n (i + 1)) = true := by decide +kernel

lemma fo_lt (n x : ℕ) : fo n x < 32 := by unfold fo; split_ifs <;> norm_num

lemma good_fo_fin {n : ℕ} (hn : n ∈ [23, 25, 27, 29, 31]) : Good (fo n) n := by
  have h := good_word (fo_fin n hn)
  rw [List.length_map, List.length_range] at h
  refine ⟨fo_lt n, fun x₁ x₂ x₃ y₁ y₂ y₃ a1 b1 a2 b2 a3 b3 c1 c2 c3 d1 d2 d3 => ?_⟩
  have e : ∀ x, 1 ≤ x → x ≤ n → word ((List.range n).map fun i => fo n (i + 1)) x = fo n x := by
    intro x a b
    unfold word
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
    simp only [Option.map_some, Option.getD_some]
    congr 1; omega
  exact h.free _ _ _ _ _ _ a1 b1 a2 b2 a3 b3 c1 c2 c3 (by rw [e _ a1 b1]; exact d1) (by rw [e _ a2 b2]; exact d2)
    (by rw [e _ a3 b3]; exact d3)

lemma fo_apex {n : ℕ} (hn : 31 ≤ n) (ho : n % 2 = 1) {x₁ x₂ x₃ y₁ y₂ y₃ : ℕ} (a1 : 1 ≤ x₁) (b1 : x₁ ≤ n) (a2 : 1 ≤ x₂)
    (b2 : x₂ ≤ n) (a3 : 1 ≤ x₃) (b3 : x₃ ≤ n) (c1 : y₁ < 5) (c2 : y₂ < 5) (c3 : y₃ < 5)
    (d1 : (fo n x₁).testBit y₁ = true) (d2 : (fo n x₂).testBit y₂ = true) (d3 : (fo n x₃).testBit y₃ = true)
    (hc : cross ((x₁ : ℤ), (y₁ : ℤ)) (x₂, y₂) (x₃, y₃) ≠ 0)
    (hd : IsoStrip.d2 ((x₁ : ℤ), (y₁ : ℤ)) (x₂, y₂) = IsoStrip.d2 ((x₁ : ℤ), (y₁ : ℤ)) (x₃, y₃)) : False := by
  have p1 := fo_bit (by omega) a1 b1 c1 d1
  have p2 := fo_bit (by omega) a2 b2 c2 d2
  have p3 := fo_bit (by omega) a3 b3 c3 d3
  by_cases hE : ExtentGE 16 ((x₁ : ℤ), (y₁ : ℤ)) (x₂, y₂) (x₃, y₃)
  · rcases long_triangle_five (by simp only []; omega) (by simp only []; omega) (by simp only []; omega) hc hd hE with h | h
    · simp only [TypeAlpha] at h
      have : (y₁ = y₂ ∧ y₂ = y₃) ∨ (x₂ = x₃ ∧ y₂ = y₃) := by omega
      apply hc
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [cross] <;> ring
    · simp only [TypeBeta] at h
      have : x₂ = x₃ ∧ y₂ = y₃ := by omega
      apply hc
      obtain ⟨rfl, rfl⟩ := this
      simp only [cross]; ring
  · simp only [ExtentGE, not_or, not_le, abs_lt] at hE
    have g31 := good_fo_fin (n := 31) (by simp)
    by_cases hl : x₁ ≤ 2 ∨ x₂ ≤ 2 ∨ x₃ ≤ 2
    · have e : ∀ x : ℕ, x ≤ 17 → fo n x = fo 31 x := by
        intro x hx; unfold fo; split_ifs <;> omega
      exact g31.free _ _ _ _ _ _ a1 (by omega) a2 (by omega) a3 (by omega) c1 c2 c3
        (by rw [← e _ (by omega)]; exact d1) (by rw [← e _ (by omega)]; exact d2) (by rw [← e _ (by omega)]; exact d3)
        ⟨hc, Or.inl hd⟩
    · by_cases hr : n ≤ x₁ + 6 ∨ n ≤ x₂ + 6 ∨ n ≤ x₃ + 6
      · obtain ⟨t, ht⟩ : ∃ t, n = 31 + t := ⟨n - 31, by omega⟩
        have e : ∀ x : ℕ, n ≤ x + 21 → x ≤ n → fo n x = fo 31 (x - t) := by
          intro x h1 h2; unfold fo; split_ifs <;> omega
        refine g31.free (x₁ - t) (x₂ - t) (x₃ - t) y₁ y₂ y₃ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          c1 c2 c3 (by rw [← e _ (by omega) b1]; exact d1) (by rw [← e _ (by omega) b2]; exact d2)
          (by rw [← e _ (by omega) b3]; exact d3) ?_
        have := isIso_shift (-(t : ℤ)) (show IsIso ((x₁ : ℤ), (y₁ : ℤ)) (x₂, y₂) (x₃, y₃) from ⟨hc, Or.inl hd⟩)
        convert this using 2 <;> omega
      · have : y₁ = y₂ ∧ y₂ = y₃ := by omega
        apply hc
        obtain ⟨rfl, rfl⟩ := this
        simp only [cross]; ring

lemma good_fo {n : ℕ} (hn : 23 ≤ n) (ho : n % 2 = 1) : Good (fo n) n := by
  rcases Nat.lt_or_ge n 31 with h | h
  · refine good_fo_fin ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  · refine ⟨fo_lt n, fun x₁ x₂ x₃ y₁ y₂ y₃ a1 b1 a2 b2 a3 b3 c1 c2 c3 d1 d2 d3 hi => ?_⟩
    obtain ⟨hc, hd | hd | hd⟩ := hi
    · exact fo_apex h ho a1 b1 a2 b2 a3 b3 c1 c2 c3 d1 d2 d3 hc hd
    · refine fo_apex h ho a2 b2 a1 b1 a3 b3 c2 c1 c3 d2 d1 d3 ?_ hd
      intro h0; apply hc; simp only [cross] at h0 ⊢; linear_combination -h0
    · refine fo_apex h ho a3 b3 a1 b1 a2 b2 c3 c1 c2 d3 d1 d2 ?_ hd
      intro h0; apply hc; simp only [cross] at h0 ⊢; linear_combination h0

/-- Sets with `n + g n` points. -/
theorem lower {n : ℕ} (hn : 1 ≤ n) :
    ∃ S : Finset Pt, (∀ P ∈ S, InStrip (n : ℤ) 5 P) ∧ IsoFree (S : Set Pt) ∧ S.card = n + g n := by
  rcases Nat.lt_or_ge n 22 with h | h
  · obtain ⟨h1, h2, h3⟩ := small_ok (n - 1) (by omega)
    rw [show n - 1 + 1 = n by omega] at h2 h3
    have := good_word h1
    rw [h2] at this
    obtain ⟨S, a, b, c⟩ := exists_of_good this
    exact ⟨S, a, b, by rw [c, h3]⟩
  · rw [g_ge h]
    rcases Nat.mod_two_eq_zero_or_one n with e | e
    · obtain ⟨⟨S, a, b, c⟩, -⟩ := Four.even_eq n (by omega) e
      refine ⟨S, fun P hP => ?_, b, c⟩
      have := a P hP
      simp only [InStrip] at this ⊢; omega
    · obtain ⟨S, a, b, c⟩ := exists_of_good (good_fo (by omega) e)
      exact ⟨S, a, b, by rw [c, cnt_fo (by omega)]⟩

end Five
end IsoStrip
