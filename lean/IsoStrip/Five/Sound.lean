import Mathlib.Tactic
import IsoStrip.Triangles.Types
import IsoStrip.Five.Defs

/-! # Five rows: soundness of the search -/

namespace IsoStrip
namespace Five

/-- `f x` is the mask of column `x`; the columns `1, …, n` contain no isosceles triangle. -/
def Free (f : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ x₁ x₂ x₃ y₁ y₂ y₃ : ℕ, 1 ≤ x₁ → x₁ ≤ n → 1 ≤ x₂ → x₂ ≤ n → 1 ≤ x₃ → x₃ ≤ n → y₁ < 5 → y₂ < 5 → y₃ < 5 →
    (f x₁).testBit y₁ = true → (f x₂).testBit y₂ = true → (f x₃).testBit y₃ = true →
    ¬ IsIso ((x₁ : ℤ), (y₁ : ℤ)) (x₂, y₂) (x₃, y₃)

structure Good (f : ℕ → ℕ) (n : ℕ) : Prop where
  lt : ∀ x, f x < 32
  free : Free f n

def pop (m : ℕ) : ℕ :=
  (m.testBit 0).toNat + (m.testBit 1).toNat + (m.testBit 2).toNat + (m.testBit 3).toNat + (m.testBit 4).toNat

def cnt (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => cnt f n + pop (f (n + 1))

/-! ## The kernel functions -/

lemma force_eq (n : ℕ) (k : ℕ → Bool) : force n k = k n := by cases n <;> rfl

lemma allL_eq {α : Type} (l : List α) (p : α → Bool) : allL l p = true ↔ ∀ a ∈ l, p a = true := by
  induction l with
  | nil => simp [allL]
  | cons a l ih =>
    have : allL (a :: l) p = cond (p a) (allL l p) false := rfl
    rw [this]; cases h : p a <;> simp [h, ih]

lemma orL_bit {α : Type} (l : List α) (p : α → ℕ) (i : ℕ) :
    (orL l p).testBit i = true ↔ ∃ a ∈ l, (p a).testBit i = true := by
  induction l with
  | nil => simp [orL]
  | cons a l ih =>
    have : orL (a :: l) p = p a ||| orL l p := rfl
    rw [this, Nat.testBit_or, Bool.or_eq_true, ih]; simp

lemma dj_false {a b : ℕ} (h : dj a b = false) : ∃ i, a.testBit i = true ∧ b.testBit i = true := by
  have h0 : a &&& b ≠ 0 := by
    intro h0
    have : dj a b = Nat.beq (a &&& b) 0 := rfl
    rw [this, h0] at h; exact absurd h (by decide)
  obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero h0
  rw [Nat.testBit_and, Bool.and_eq_true] at hi
  exact ⟨i, hi⟩

lemma bitv_ne {W a : ℕ} (h : Nat.beq (bitv W a) 0 = false) : W.testBit a = true := by
  by_contra hc
  have : bitv W a = 0 := by
    have e : bitv W a = (W / 2 ^ a) &&& 1 := rfl
    rw [e, Nat.and_one_is_mod, ← Nat.shiftRight_eq_div_pow]
    have := Bool.not_eq_true _ ▸ hc
    rw [Nat.testBit_eq_decide_div_mod_eq] at this
    rw [Nat.shiftRight_eq_div_pow]
    simp at this; omega
  rw [this] at h; exact absurd h (by decide)

instance (A B C : Pt) : Decidable (IsIso A B C) := by unfold IsIso; infer_instance

/-- The point of the window bit `a`, relative to the new column. -/
def wpt (a : ℕ) : Pt := (-((a / 5 : ℕ) : ℤ) - 1, ((a % 5 : ℕ) : ℤ))

set_option maxRecDepth 100000 in
lemma sh1_ok : ∀ g ∈ sh1, ∀ p ∈ g.2, p.2 < 5 ∧ IsIso (wpt g.1) (wpt p.1) (0, (p.2 : ℤ)) := by decide +kernel

lemma short_bit {W y : ℕ} (h : (short W).testBit y = true) : y < 5 ∧ ∃ a b, W.testBit a = true ∧
    W.testBit b = true ∧ IsIso (wpt a) (wpt b) (0, (y : ℤ)) := by
  unfold short at h
  obtain ⟨g, hg, h⟩ := (orL_bit _ _ _).1 h
  cases h1 : Nat.beq (bitv W g.1) 0
  · rw [h1] at h
    obtain ⟨p, hp, h⟩ := (orL_bit _ _ _).1 h
    cases h2 : Nat.beq (bitv W p.1) 0
    · rw [h2] at h
      have h : (2 ^ p.2).testBit y = true := h
      rw [Nat.testBit_two_pow, decide_eq_true_eq] at h
      subst h
      have := sh1_ok g hg p hp
      exact ⟨this.1, g.1, p.1, bitv_ne h1, bitv_ne h2, this.2⟩
    · rw [h2] at h; simp at h
  · rw [h1] at h; simp at h

/-- What the search uses about the entry of a column. -/
def colOK (m : ℕ × ℕ × ℕ × ℕ × ℕ) : Prop :=
  m.2.1 = pop m.1 ∧ m.2.2.1 < 2 ^ 320 ∧ m.2.2.2.2 < 2 ^ 80 ∧ m.2.2.2.1 < 32 ∧
  (∀ o < 64, ∀ y < 5, m.2.2.1.testBit (5 * o + y) = true → ∃ y' < 5, y' ≠ y ∧ m.1.testBit y' = true) ∧
  (∀ y < 5, m.2.2.2.1.testBit y = true → ∃ d < 5, 1 ≤ d ∧ d ≤ y ∧ y + d < 5 ∧ m.1.testBit (y - d) = true ∧ m.1.testBit (y + d) = true) ∧
  (∀ a < 80, m.2.2.2.2.testBit a = true → ∃ y₁ < 5, ∃ y₂ < 5, m.1.testBit y₁ = true ∧ m.1.testBit y₂ = true ∧
    IsIso (0, (y₁ : ℤ)) (0, (y₂ : ℤ)) (wpt a))

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4000 in
instance (m : ℕ × ℕ × ℕ × ℕ × ℕ) : Decidable (colOK m) := by unfold colOK; infer_instance

set_option maxRecDepth 100000 in
lemma cols_ok : ∀ m ∈ cols, colOK m := by decide +kernel

set_option maxRecDepth 100000 in
lemma cols_mem : ∀ m < 32, ∃ t ∈ cols, t.1 = m := by decide +kernel

/-! ## Nodes -/

/-- The node `(W, X, U, B)` at column `A`; the word `W` is exact for the columns after `s`; `N` is the last column. -/
structure Geo (f : ℕ → ℕ) (N s A W X U B : ℕ) : Prop where
  hs : s ≤ A
  wl : W < 32 ^ (A - s)
  we : ∀ o < A - s, W / 32 ^ o % 32 = f (A - o)
  x : ∀ o y, y < 5 → X.testBit (5 * o + y) = true → A + 1 + o ≤ N → (f (A + 1 + o)).testBit y = true → False
  u : ∀ y, U.testBit y = true → ∃ x, 1 ≤ x ∧ x ≤ A ∧ (f x).testBit y = true
  b : ∀ y, B.testBit y = true → ∀ x, A < x → x ≤ N → (f x).testBit y = true → False

lemma lt5 {m y : ℕ} (hm : m < 32) (h : m.testBit y = true) : y < 5 := by
  by_contra hc
  have : m < 2 ^ y := lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) (by omega) : 2 ^ 5 ≤ 2 ^ y)
  rw [Nat.testBit_lt_two_pow this] at h; exact absurd h (by decide)

lemma bit_digit (W o y : ℕ) (hy : y < 5) : (W / 32 ^ o % 32).testBit y = W.testBit (5 * o + y) := by
  rw [show (32 : ℕ) = 2 ^ 5 by norm_num, Nat.testBit_mod_two_pow, ← pow_mul, Nat.testBit_div_two_pow]
  simp [hy, Nat.add_comm]

lemma Geo.bit {f : ℕ → ℕ} {N s A W X U B : ℕ} (G : Geo f N s A W X U B) {o y : ℕ} (hy : y < 5)
    (h : W.testBit (5 * o + y) = true) : o < A - s ∧ (f (A - o)).testBit y = true := by
  have ho : o < A - s := by
    by_contra hc
    have : W < 2 ^ (5 * o + y) := by
      refine lt_of_lt_of_le G.wl ?_
      rw [show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow this] at h; exact absurd h (by decide)
  exact ⟨ho, by rw [← G.we o ho, bit_digit _ _ _ hy]; exact h⟩

lemma isIso_shift {a b c d e i : ℤ} (t : ℤ) (h : IsIso (a, b) (c, d) (e, i)) :
    IsIso (a + t, b) (c + t, d) (e + t, i) := by
  have := (isIso_translate (a, b) (c, d) (e, i) (t, 0)).2 h
  simpa using this

/-- The new column `m` is consistent, and the new node describes the word. -/
lemma Geo.step {f : ℕ → ℕ} {N s A W X U B : ℕ} (hf : Good f N) (G : Geo f N s A W X U B) (hA : A + 1 ≤ N)
    {m : ℕ × ℕ × ℕ × ℕ × ℕ} (hm : m ∈ cols) (e : m.1 = f (A + 1)) :
    dj m.1 (Nat.lor (Nat.lor (Nat.land X 31) B) (short W)) = true ∧
    dj m.2.2.2.1 U = true ∧ dj m.2.2.2.2 W = true ∧
    Geo f N s (A + 1) (Nat.add (Nat.mul 32 W) m.1) (Nat.lor (Nat.div X 32) (Nat.land W m.2.2.1)) (Nat.lor U m.1)
      (Nat.lor B m.2.2.2.1) := by
  obtain ⟨h1, h2, h3, h4, hal, hpr, htw⟩ := cols_ok m hm
  have hlt := hf.lt (A + 1)
  have wp : ∀ a, W.testBit a = true → 1 ≤ A - a / 5 ∧ a / 5 < A ∧ (f (A - a / 5)).testBit (a % 5) = true := by
    intro a ha
    have := G.bit (o := a / 5) (y := a % 5) (by omega) (by rw [Nat.div_add_mod]; exact ha)
    exact ⟨by omega, by omega, this.2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra hc
    obtain ⟨y, hy1, hy2⟩ := dj_false (Bool.not_eq_true _ ▸ hc)
    rw [e] at hy1
    have hy5 := lt5 hlt hy1
    have hy2 : ((X &&& 31 ||| B) ||| short W).testBit y = true := hy2
    rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true] at hy2
    rcases hy2 with (⟨h, -⟩ | h) | h
    · exact G.x 0 y hy5 (by simpa using h) (by omega) (by simpa using hy1)
    · exact G.b y h (A + 1) (by omega) hA hy1
    · obtain ⟨-, a, b, ha, hb, hi⟩ := short_bit h
      obtain ⟨a1, a2, a3⟩ := wp a ha
      obtain ⟨b1, b2, b3⟩ := wp b hb
      refine hf.free _ _ _ _ _ _ a1 (by omega) b1 (by omega) (by omega) hA (by omega) (by omega) hy5 a3 b3 hy1 ?_
      have := isIso_shift ((A : ℤ) + 1) hi
      convert this using 2 <;> push_cast <;> omega
  · by_contra hc
    obtain ⟨y, hy1, hy2⟩ := dj_false (Bool.not_eq_true _ ▸ hc)
    have hy5 := lt5 h4 hy1
    obtain ⟨d, -, d1, d2, d3, p1, p2⟩ := hpr y hy5 hy1
    rw [e] at p1 p2
    obtain ⟨x, x1, x2, x3⟩ := G.u y hy2
    refine hf.free _ _ _ _ _ _ (by omega) hA (by omega) hA x1 (by omega) (by omega) d3 hy5 p1 p2 x3 ?_
    refine ⟨?_, Or.inr (Or.inr ?_)⟩
    · simp only [cross]; push_cast [Nat.cast_sub d2]
      have : ((d : ℤ) * 2) * ((x : ℤ) - (A + 1)) ≠ 0 := mul_ne_zero (by omega) (by omega)
      intro h; apply this; linarith
    · simp only [IsoStrip.d2]; push_cast [Nat.cast_sub d2]; ring
  · by_contra hc
    obtain ⟨a, ha1, ha2⟩ := dj_false (Bool.not_eq_true _ ▸ hc)
    have ha80 : a < 80 := by
      by_contra hc
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h3 (Nat.pow_le_pow_right (by norm_num) (by omega)))] at ha1
      exact absurd ha1 (by decide)
    obtain ⟨y1, l1, y2, l2, p1, p2, hi⟩ := htw a ha80 ha1
    rw [e] at p1 p2
    obtain ⟨a1, a2, a3⟩ := wp a ha2
    refine hf.free _ _ _ _ _ _ (by omega) hA (by omega) hA a1 (by omega) l1 l2 (by omega) p1 p2 a3 ?_
    have := isIso_shift ((A : ℤ) + 1) hi
    convert this using 2 <;> push_cast <;> omega
  · have hs := G.hs
    have hWe : Nat.add (Nat.mul 32 W) m.1 = 32 * W + m.1 := rfl
    rw [hWe]
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show A + 1 - s = (A - s) + 1 by omega, pow_succ]
      have := G.wl; omega
    · intro o ho
      rcases o with _ | o
      · simp only [pow_zero, Nat.div_one, Nat.sub_zero]; rw [← e]; omega
      · rw [show A + 1 - (o + 1) = A - o by omega, ← G.we o (by omega), pow_succ', ← Nat.div_div_eq_div_mul]
        congr 2; omega
    · intro o y hy h ho hfy
      have h : (X / 32 ||| W &&& m.2.2.1).testBit (5 * o + y) = true := h
      rw [Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with h | ⟨h, h'⟩
      · refine G.x (o + 1) y hy ?_ (by omega) (by rw [show A + 1 + (o + 1) = A + 1 + 1 + o by omega]; exact hfy)
        rw [show (32 : ℕ) = 2 ^ 5 by norm_num, Nat.testBit_div_two_pow] at h
        rw [show 5 * (o + 1) + y = 5 * o + y + 5 by ring]; exact h
      · have ho64 : 5 * o + y < 320 := by
          by_contra hc
          rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by norm_num) (by omega)))] at h'
          exact absurd h' (by decide)
        obtain ⟨y', y5, hne, hy'⟩ := hal o (by omega) y hy h'
        rw [e] at hy'
        obtain ⟨o1, o2⟩ := G.bit hy h
        refine hf.free _ _ _ _ _ _ (by omega) (by omega) (by omega) ho (by omega) hA hy hy y5 o2 hfy hy' ?_
        exact types_I (by omega) (by push_cast [Nat.cast_sub (show o ≤ A by omega)]; ring) (by exact_mod_cast hne)
    · intro y h
      have h : (U ||| m.1).testBit y = true := h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨x, a, b, c⟩ := G.u y h; exact ⟨x, a, by omega, c⟩
      · exact ⟨A + 1, by omega, le_rfl, by rw [← e]; exact h⟩
    · intro y h x hx1 hx2 hx3
      have h : (B ||| m.2.2.2.1).testBit y = true := h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · exact G.b y h x (by omega) hx2 hx3
      · have hy5 := lt5 h4 h
        obtain ⟨d, -, d1, d2, d3, p1, p2⟩ := hpr y hy5 h
        rw [e] at p1 p2
        refine hf.free _ _ _ _ _ _ (by omega) hA (by omega) hA (by omega) hx2 (by omega) d3 hy5 p1 p2 hx3 ?_
        refine ⟨?_, Or.inr (Or.inr ?_)⟩
        · simp only [cross]; push_cast [Nat.cast_sub d2]
          have : ((d : ℤ) * 2) * ((x : ℤ) - (A + 1)) ≠ 0 := mul_ne_zero (by omega) (by omega)
          intro h; apply this; linarith
        · simp only [IsoStrip.d2]; push_cast [Nat.cast_sub d2]; ring

/-- Soundness. The node of length `L` ends at column `a + L`, and `C L` is its number of points. -/
theorem go_sound {f : ℕ → ℕ} {N s a : ℕ} (hf : Good f N) (p : Par) (R : ℕ → ℕ → Prop) (C : ℕ → ℕ) (L₀ : ℕ)
    (hC : ∀ L, L₀ ≤ L → C (L + 1) = C L + pop (f (a + L + 1)))
    (hR : ∀ L F, L₀ ≤ L → a + L + 1 ≤ N → R L F →
      p.prof (L + 1) (C L) (C (L + 1)) F ≠ 0 ∧ R (L + 1) (p.prof (L + 1) (C L) (C (L + 1)) F)) :
    ∀ k L F W X U B, L₀ ≤ L → a + L ≤ N → Geo f N s (a + L) W X U B → R L F → go p k L (C L) F W X U B = true →
      (∃ L' W' X' U' B', L < L' ∧ a + L' ≤ N ∧ Geo f N s (a + L') W' X' U' B' ∧ p.leaf L' (C L') W' = true) ∨
      (N < a + L + k ∧ ∃ L' F' W' X' U' B', a + L' = N ∧ L ≤ L' ∧ Geo f N s (a + L') W' X' U' B' ∧ R L' F' ∧
        (L < L' → p.leaf L' (C L') W' = false ∧ p.fail L' (C L') F' W' = false)) := by
  intro k
  induction k with
  | zero => intro L F W X U B _ _ _ _ h; exact absurd h (by simp [go])
  | succ k ih =>
    intro L F W X U B hL₀ hLN G hr h
    rcases Nat.lt_or_ge (a + L) N with hlt | hge
    · obtain ⟨m, hm, e⟩ := cols_mem _ (hf.lt (a + L + 1))
      obtain ⟨t1, t2, t3, G'⟩ := G.step hf hlt hm e
      rw [go_succ, force_eq, force_eq, allL_eq] at h
      have h1 := h m hm
      have hc : Nat.add (C L) m.2.1 = C (L + 1) := by
        rw [hC L hL₀, ← e, ← (cols_ok m hm).1]; rfl
      obtain ⟨r0, r1⟩ := hR L F hL₀ hlt hr
      rw [t1, cond_true, force_eq, force_eq, hc, t2, t3] at h1
      have hb : Nat.beq (p.prof (Nat.succ L) (C L) (C (L + 1)) F) 0 = false := by
        cases hq : Nat.beq (p.prof (Nat.succ L) (C L) (C (L + 1)) F) 0
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hq) r0
      rw [hb] at h1
      simp only [cond_true, cond_false, force_eq] at h1
      have G' : Geo f N s (a + (L + 1)) _ _ _ _ := G'
      cases hl : p.leaf (Nat.succ L) (C (L + 1)) (Nat.add (Nat.mul 32 W) m.1)
      · rw [hl, cond_false] at h1
        cases hfl : p.fail (Nat.succ L) (C (L + 1)) (p.prof (Nat.succ L) (C L) (C (L + 1)) F) (Nat.add (Nat.mul 32 W) m.1)
        · rw [hfl, cond_false] at h1
          rcases Nat.lt_or_ge (a + (L + 1)) N with hh | hh
          · rcases ih (L + 1) _ _ _ _ _ (by omega) (by omega) G' r1 h1 with
              ⟨L', W', X', U', B', q1, q2, q3, q4⟩ | ⟨q0, L', F', W', X', U', B', q1, q2, q3, q4, q5⟩
            · exact Or.inl ⟨L', W', X', U', B', by omega, q2, q3, q4⟩
            · exact Or.inr ⟨by omega, L', F', W', X', U', B', q1, by omega, q3, q4, fun _ => q5 (by omega)⟩
          · refine Or.inr ⟨?_, L + 1, _, _, _, _, _, by omega, by omega, G', r1, fun _ => ⟨hl, hfl⟩⟩
            rcases k with _ | k
            · exact absurd h1 (by simp [go])
            · omega
        · rw [hfl] at h1; exact absurd h1 (by simp)
      · exact Or.inl ⟨L + 1, _, _, _, _, by omega, by omega, G', hl⟩
    · exact Or.inr ⟨by omega, L, F, W, X, U, B, by omega, le_rfl, G, hr, fun h => by omega⟩

end Five
end IsoStrip
