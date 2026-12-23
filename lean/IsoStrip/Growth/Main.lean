import IsoStrip.Basic

/-!
# The excess grows with the number of rows (Paper B, Theorem 18)

For odd primes `p` with `p_max ^ 2 < 2 p_min ^ 2`, a column with points at the heights `p` followed by columns with one point, in row `0` before
column `c` and in row `1` from column `c` on, is isosceles-free. The same can be done at both ends.
-/

open Finset

namespace IsoStrip
namespace Growth

/-- The hypotheses at one end: odd primes, and a place `c` for the step. -/
structure End (P : Finset ℕ) (c : ℤ) : Prop where
  prime : ∀ p ∈ P, p.Prime
  odd : ∀ p ∈ P, p % 2 = 1
  lo : ∀ p ∈ P, (p : ℤ) ^ 2 < 2 * c
  hi : ∀ p ∈ P, c ≤ (p : ℤ) ^ 2

/-- The only divisor `δ` of `p ^ 2` with `δ < p ^ 2 / δ` is `1`. -/
lemma prime_sq {p : ℕ} (hp : p.Prime) {y δ : ℤ} (hδ : 0 < δ) (hy : δ < y) (h : y * δ = (p : ℤ) ^ 2) : y = (p : ℤ) ^ 2 := by
  have hdvd : δ.toNat ∣ p ^ 2 := by
    have : (δ.toNat : ℤ) ∣ ((p ^ 2 : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg hδ.le]; exact ⟨y, by push_cast; linarith⟩
    exact_mod_cast this
  obtain ⟨m, hm, hmr⟩ := (Nat.dvd_prime_pow hp).1 hdvd
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hmr' : δ = (p : ℤ) ^ m := by rw [← Int.toNat_of_nonneg hδ.le, hmr]; push_cast; rfl
  interval_cases m
  · rw [hmr'] at h; linarith
  · rw [hmr', pow_one] at h hy
    nlinarith
  · rw [hmr'] at h hy
    nlinarith [pow_pos hp0 2]

/-- The key step (Paper B, Lemma 19): `ε = 1` at the left end and `ε = -1` at the right end; the row is `0` before the step and `ε` after it. -/
lemma key {p : ℕ} (hp : p.Prime) (ho : p % 2 = 1) {c x y ε r s : ℤ} (hε : ε = 1 ∨ ε = -1) (lo : (p : ℤ) ^ 2 < 2 * c) (hi : c ≤ (p : ℤ) ^ 2)
    (hx : 1 ≤ x) (hr : (x < c ∧ r = 0) ∨ (c ≤ x ∧ r = ε)) (hs : (y < c ∧ s = 0) ∨ (c ≤ y ∧ s = ε)) (hy : 1 ≤ y)
    (hF : y * (y - 2 * x) = ((p : ℤ) - r) ^ 2 - (s - r) ^ 2) : False := by
  have hp3 : (3 : ℤ) ≤ p := by have := hp.two_le; omega
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (p : ℤ) = 2 * m + 1 := ⟨p / 2, by omega⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, y - 2 * x = δ := ⟨_, rfl⟩
  rw [hδ] at hF
  have even : ∀ M : ℤ, y * δ = 2 * M → 2 * M ≤ (p + 1) ^ 2 → 0 < M → y ≤ M := by
    intro M h1 h2 h3
    have d0 : 0 < δ := by by_contra hh; nlinarith
    have d2 : 2 ≤ δ := by
      by_contra hh
      obtain rfl : δ = 1 := by omega
      omega
    nlinarith
  rcases hr with ⟨hr, rfl⟩ | ⟨hr, rfl⟩ <;> rcases hs with ⟨hs, rfl⟩ | ⟨hs, rfl⟩
  · -- both before the step
    have h0 : y * δ = (p : ℤ) ^ 2 := by rw [hF]; ring
    have d0 : 0 < δ := by by_contra hh; nlinarith
    have := prime_sq hp d0 (by omega) h0
    omega
  · -- the apex before the step, the other point after it
    have e2 : s ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
    have := even (2 * m ^ 2 + 2 * m) (by rw [hF, hm]; linear_combination -e2) (by rw [hm]; nlinarith) (by nlinarith)
    rw [hm] at lo; nlinarith
  · -- impossible: `y < x`
    have e2 : r ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
    have : 0 < y * δ := by rw [hF]; rcases hε with rfl | rfl <;> nlinarith
    have : 0 < δ := by by_contra hh; nlinarith
    omega
  · -- both after the step
    have h0 : y * δ = ((p : ℤ) - s) ^ 2 := by rw [hF]; ring
    have := even (((p : ℤ) - s) ^ 2 / 2) (by
        rw [h0]; rcases hε with rfl | rfl
        · rw [hm, show (2 * m + 1 - 1) ^ 2 = 2 * (2 * m ^ 2) by ring]; omega
        · rw [hm, show (2 * m + 1 - -1) ^ 2 = 2 * (2 * (m + 1) ^ 2) by ring]; omega)
      (by rcases hε with rfl | rfl
          · rw [hm, show (2 * m + 1 - 1) ^ 2 = 2 * (2 * m ^ 2) by ring]; rw [Int.mul_ediv_cancel_left _ (by norm_num)]; nlinarith
          · rw [hm, show (2 * m + 1 - -1) ^ 2 = 2 * (2 * (m + 1) ^ 2) by ring]; rw [Int.mul_ediv_cancel_left _ (by norm_num)]; nlinarith)
      (by rcases hε with rfl | rfl
          · rw [hm, show (2 * m + 1 - 1) ^ 2 = 2 * (2 * m ^ 2) by ring]; rw [Int.mul_ediv_cancel_left _ (by norm_num)]; nlinarith
          · rw [hm, show (2 * m + 1 - -1) ^ 2 = 2 * (2 * (m + 1) ^ 2) by ring]; rw [Int.mul_ediv_cancel_left _ (by norm_num)]; nlinarith)
    have d0 : 0 < δ := by
      have : 0 < y * δ := by rw [h0]; rcases hε with rfl | rfl <;> nlinarith
      by_contra hh; nlinarith
    have : ((p : ℤ) - s) ^ 2 / 2 ≤ 2 * (m + 1) ^ 2 := by
      rcases hε with rfl | rfl
      · rw [hm, show (2 * m + 1 - 1) ^ 2 = 2 * (2 * m ^ 2) by ring, Int.mul_ediv_cancel_left _ (by norm_num)]; nlinarith
      · rw [hm, show (2 * m + 1 - -1) ^ 2 = 2 * (2 * (m + 1) ^ 2) by ring, Int.mul_ediv_cancel_left _ (by norm_num)]
    rw [hm] at lo
    nlinarith

/-- A nonzero number is not smaller than its divisors. -/
lemma big {a b F : ℤ} (h : a * b = F) (hF : F ≠ 0) (h1 : F < a) (h2 : -F < a) : False := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · nlinarith
  · exact hF (by rw [← h]; ring)
  · nlinarith

/-- The run as seen from one end: row `0` in the first columns, `ε` in the middle, `2 ε` in the last columns. -/
structure Run (c m' m ε : ℤ) (f : ℤ → ℤ) : Prop where
  eps : ε = 1 ∨ ε = -1
  row : ∀ x, 1 ≤ x → x < m → (x < c ∧ f x = 0) ∨ (c ≤ x ∧ x ≤ m' ∧ f x = ε) ∨ (m' < x ∧ c < x ∧ f x = 2 * ε)

section
variable {P : Finset ℕ} {c m' m ε K : ℤ} {f : ℤ → ℤ}

lemma End.three (hP : End P c) {p : ℕ} (hp : p ∈ P) : (3 : ℤ) ≤ p := by
  have := (hP.prime p hp).two_le; have := hP.odd p hp; omega

/-- Apex in the run, one point in the end column. -/
lemma apexRun (hP : End P c) (hf : Run c m' m ε f) (hK : ∀ p ∈ P, (p : ℤ) ≤ K) (hm : (K + 4) ^ 2 ≤ m') (hmm : m ≤ 2 * m')
    {p : ℕ} (hp : p ∈ P) {x y : ℤ} (x1 : 1 ≤ x) (x2 : x < m) (y1 : 1 ≤ y) (y2 : y < m)
    (h : x ^ 2 + ((p : ℤ) - f x) ^ 2 = (y - x) ^ 2 + (f y - f x) ^ 2) : False := by
  have p3 := hP.three hp
  have pK := hK p hp
  have hF : y * (y - 2 * x) = ((p : ℤ) - f x) ^ 2 - (f y - f x) ^ 2 := by linear_combination -h
  have pp : (p : ℤ) ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (by omega) pK 2
  rcases hf.row x x1 x2 with ⟨a1, a2⟩ | ⟨a1, a3, a2⟩ | ⟨a1, a3, a2⟩
  · rcases hf.row y y1 y2 with ⟨b1, b2⟩ | ⟨b1, b3, b2⟩ | ⟨b1, b3, b2⟩
    · exact key (hP.prime p hp) (hP.odd p hp) hf.eps (hP.lo p hp) (hP.hi p hp) x1 (Or.inl ⟨a1, a2⟩) (Or.inl ⟨b1, b2⟩) y1 hF
    · exact key (hP.prime p hp) (hP.odd p hp) hf.eps (hP.lo p hp) (hP.hi p hp) x1 (Or.inl ⟨a1, a2⟩) (Or.inr ⟨b1, b2⟩) y1 hF
    · rw [a2, b2] at hF
      rcases hf.eps with rfl | rfl <;> exact big hF (by nlinarith) (by nlinarith) (by nlinarith)
  · rcases hf.row y y1 y2 with ⟨b1, b2⟩ | ⟨b1, b3, b2⟩ | ⟨b1, b3, b2⟩
    · exact key (hP.prime p hp) (hP.odd p hp) hf.eps (hP.lo p hp) (hP.hi p hp) x1 (Or.inr ⟨a1, a2⟩) (Or.inl ⟨b1, b2⟩) y1 hF
    · exact key (hP.prime p hp) (hP.odd p hp) hf.eps (hP.lo p hp) (hP.hi p hp) x1 (Or.inr ⟨a1, a2⟩) (Or.inr ⟨b1, b2⟩) y1 hF
    · rw [a2, b2] at hF
      rcases hf.eps with rfl | rfl <;> exact big hF (by nlinarith) (by nlinarith) (by nlinarith)
  · -- here `y < 2 x`, and `y (2 x - y) ≥ 2 x - 1` is too large
    have k1 : 2 * x - 1 ≤ y * (2 * x - y) := by nlinarith [mul_nonneg (show 0 ≤ y - 1 by omega) (show 0 ≤ 2 * x - y - 1 by omega)]
    have k2 : (f y - f x) ^ 2 ≤ 4 := by
      rw [a2]
      rcases hf.row y y1 y2 with ⟨b1, b2⟩ | ⟨b1, b3, b2⟩ | ⟨b1, b3, b2⟩ <;> rw [b2] <;> rcases hf.eps with rfl | rfl <;> norm_num
    nlinarith [sq_nonneg ((p : ℤ) - f x)]

/-- Apex in the end column, two points of the run. -/
lemma apexEnd (hP : End P c) (hf : Run c m' m ε f)
    {p : ℕ} (hp : p ∈ P) {x y : ℤ} (x1 : 1 ≤ x) (hxy : x < y) (y2 : y < m)
    (h : x ^ 2 + ((p : ℤ) - f x) ^ 2 = y ^ 2 + ((p : ℤ) - f y) ^ 2) : False := by
  have p3 := hP.three hp
  have lo := hP.lo p hp
  have k : 2 * y - 1 ≤ y ^ 2 - x ^ 2 := by nlinarith
  rcases hf.row x x1 (by omega) with ⟨a1, a2⟩ | ⟨a1, a3, a2⟩ | ⟨a1, a3, a2⟩ <;>
  rcases hf.row y (by omega) y2 with ⟨b1, b2⟩ | ⟨b1, b3, b2⟩ | ⟨b1, b3, b2⟩ <;> rw [a2, b2] at h <;>
  rcases hf.eps with rfl | rfl <;> first | omega | nlinarith

/-- Two points in the end column, one of them the apex, and a point of the run. -/
lemma apexEnd' (hP : End P c) (hf : Run c m' m ε f) (hK : ∀ p ∈ P, (p : ℤ) ≤ K) (hm : (K + 4) ^ 2 ≤ m')
    {p q : ℕ} (hp : p ∈ P) (hq : q ∈ P) {x : ℤ} (x1 : 1 ≤ x) (x2 : x < m)
    (h : x ^ 2 + ((p : ℤ) - f x) ^ 2 = ((p : ℤ) - q) ^ 2) : False := by
  have p3 := hP.three hp
  have q3 := hP.three hq
  have pK := hK p hp
  have qK := hK q hq
  have close : (q : ℤ) ≤ 2 * p - 2 := by
    by_contra hh
    have := hP.lo q hq; have := hP.hi p hp
    nlinarith
  have near : ∀ t : ℤ, (p : ℤ) - 1 ≤ t → x ^ 2 + t ^ 2 = ((p : ℤ) - q) ^ 2 → False := by
    intro t ht h
    have : ((p : ℤ) - q) ^ 2 ≤ t ^ 2 := by apply sq_le_sq'  <;> omega
    nlinarith
  rcases hf.row x x1 x2 with ⟨a1, a2⟩ | ⟨a1, a3, a2⟩ | ⟨a1, a3, a2⟩
  · exact near _ (by omega) h
  · exact near _ (by rcases hf.eps with h | h <;> omega) h
  · have : ((p : ℤ) - q) ^ 2 ≤ K ^ 2 := by apply sq_le_sq' <;> omega
    nlinarith [sq_nonneg ((p : ℤ) - f x)]

/-- Two points in the end column, apex in the run. -/
lemma apexRun' (hP : End P c) (hf : Run c m' m ε f) {p q : ℕ} (hp : p ∈ P) (hq : q ∈ P) {x : ℤ} (x1 : 1 ≤ x) (x2 : x < m)
    (h : ((p : ℤ) - f x) ^ 2 = ((q : ℤ) - f x) ^ 2) : p = q := by
  have p3 := hP.three hp
  have q3 := hP.three hq
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with e | e
  · omega
  · exfalso
    rcases hf.row x x1 x2 with ⟨a1, a2⟩ | ⟨a1, a3, a2⟩ | ⟨a1, a3, a2⟩ <;> rcases hf.eps with h | h <;> omega

end

/-! ### The set with two ends -/

/-- The row of the run in column `x`. -/
def rho (c d m x : ℤ) : ℤ := if x < c then 0 else if x ≤ m - d then 1 else 2

/-- The hypotheses on both ends. -/
structure Two (P Q : Finset ℕ) (c d m K : ℤ) : Prop where
  left : End P c
  right : End Q d
  sep : ∀ p ∈ P, ∀ q ∈ Q, q + 2 < p
  pK : ∀ p ∈ P, (p : ℤ) ≤ K
  qK : ∀ q ∈ Q, (q : ℤ) + 2 ≤ K
  c1 : 1 ≤ c
  d1 : 1 ≤ d
  K0 : 0 ≤ K
  hm : 2 * c + 2 * d + 2 * (K + 4) ^ 2 ≤ m

variable {P Q : Finset ℕ} {c d m K : ℤ}

lemma rho_cases (h : Two P Q c d m K) (x : ℤ) :
    (x < c ∧ rho c d m x = 0) ∨ (c ≤ x ∧ x ≤ m - d ∧ rho c d m x = 1) ∨ (m - d < x ∧ c < x ∧ rho c d m x = 2) := by
  have := h.hm; have := sq_nonneg (K + 4); have := h.d1; have := h.c1
  unfold rho
  split_ifs <;> omega

lemma run_left (h : Two P Q c d m K) : Run c (m - d) m 1 (rho c d m) :=
  ⟨Or.inl rfl, fun x _ _ => by have := rho_cases h x; omega⟩

lemma run_right (h : Two P Q c d m K) : Run d (m - c) m (-1) (fun x => rho c d m (m - x) - 2) := by
  have := h.hm; have := sq_nonneg (K + 4); have := h.d1; have := h.c1
  exact ⟨Or.inr rfl, fun x _ _ => by have := rho_cases h (m - x); omega⟩

/-- No triangle inside the run. -/
lemma run_aux (h : Two P Q c d m K) {x u v : ℤ} (hlt : |u - x| < |v - x|)
    (hd : (u - x) ^ 2 + (rho c d m u - rho c d m x) ^ 2 = (v - x) ^ 2 + (rho c d m v - rho c d m x) ^ 2) : False := by
  have hm := h.hm; have := sq_nonneg (K + 4); have d1 := h.d1; have c1 := h.c1
  have hsq : |u - x| ^ 2 + (rho c d m u - rho c d m x) ^ 2 = |v - x| ^ 2 + (rho c d m v - rho c d m x) ^ 2 := by
    rw [sq_abs, sq_abs]; exact hd
  have ha := abs_nonneg (u - x)
  have hw := sq_nonneg (rho c d m v - rho c d m x)
  have far : (rho c d m u - rho c d m x) ^ 2 = 0 ∨ ((rho c d m u - rho c d m x) ^ 2 = 1 ∧ 1 ≤ |u - x|) ∨
      ((rho c d m u - rho c d m x) ^ 2 = 4 ∧ 2 ≤ |u - x|) := by
    rcases abs_cases (u - x) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;>
    rcases rho_cases h u with ⟨a1, a2⟩ | ⟨a1, a3, a2⟩ | ⟨a1, a3, a2⟩ <;> rcases rho_cases h x with ⟨b1, b2⟩ | ⟨b1, b3, b2⟩ | ⟨b1, b3, b2⟩ <;>
    rw [a2, b2] <;> norm_num <;> omega
  generalize |u - x| = a at *
  generalize |v - x| = b at *
  generalize (rho c d m v - rho c d m x) ^ 2 = w at *
  generalize (rho c d m u - rho c d m x) ^ 2 = t at *
  have : a ^ 2 + 2 * a + 1 ≤ b ^ 2 := by nlinarith
  have : a ^ 2 + (2 * a + 1) ≤ a ^ 2 + t := by linarith
  omega

lemma rho_mono (h : Two P Q c d m K) {x y : ℤ} (hxy : x ≤ y) : rho c d m x ≤ rho c d m y := by
  have := rho_cases h x; have := rho_cases h y
  have := h.hm; have := sq_nonneg (K + 4); have := h.d1; have := h.c1
  omega

lemma run_apex (h : Two P Q c d m K) {x u v : ℤ}
    (hc : cross (x, rho c d m x) (u, rho c d m u) (v, rho c d m v) ≠ 0)
    (hd : d2 (x, rho c d m x) (u, rho c d m u) = d2 (x, rho c d m x) (v, rho c d m v)) : False := by
  simp only [d2] at hd
  have hd' : (u - x) ^ 2 + (rho c d m u - rho c d m x) ^ 2 = (v - x) ^ 2 + (rho c d m v - rho c d m x) ^ 2 := by
    linear_combination hd
  rcases lt_trichotomy |u - x| |v - x| with hh | hh | hh
  · exact run_aux h hh hd'
  · rcases abs_eq_abs.1 hh with e | e
    · obtain rfl : u = v := by omega
      apply hc; simp only [cross]; ring
    · have e2 : (v - x) ^ 2 = (u - x) ^ 2 := by rw [e]; ring
      have e3 : (rho c d m u - rho c d m x) ^ 2 = (rho c d m v - rho c d m x) ^ 2 := by linarith
      have e4 : rho c d m u - rho c d m x = -(rho c d m v - rho c d m x) := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 e3 with e4 | e4
        · rcases le_total u x with hu | hu
          · have := rho_mono h hu
            have := rho_mono h (show x ≤ v by omega)
            omega
          · have := rho_mono h hu
            have := rho_mono h (show v ≤ x by omega)
            omega
        · exact e4
      apply hc; simp only [cross]
      linear_combination (rho c d m v - rho c d m x) * e - (v - x) * e4
  · exact run_aux h hh hd'.symm

/-- The points of the set. -/
inductive Mem (P Q : Finset ℕ) (c d m : ℤ) : Pt → Prop
  | left (p : ℕ) (hp : p ∈ P) : Mem P Q c d m (0, (p : ℤ))
  | right (q : ℕ) (hq : q ∈ Q) : Mem P Q c d m (m, (q : ℤ) + 2)
  | run (x : ℤ) (h1 : 1 ≤ x) (h2 : x < m) : Mem P Q c d m (x, rho c d m x)

lemma mem_apex (h : Two P Q c d m K) {A B C : Pt} (hA : Mem P Q c d m A) (hB : Mem P Q c d m B) (hC : Mem P Q c d m C)
    (hc : cross A B C ≠ 0) (hd : d2 A B = d2 A C) : False := by
  have hm := h.hm; have d1 := h.d1; have c1 := h.c1; have K0 := h.K0
  have hK4 := sq_nonneg (K + 4)
  have L := run_left h
  have R := run_right h
  have hKL : (K + 4) ^ 2 ≤ m - d := by omega
  have hKR : (K + 4) ^ 2 ≤ m - c := by omega
  have qK' : ∀ q ∈ Q, (q : ℤ) ≤ K := fun q hq => by have := h.qK q hq; omega
  have rr : ∀ x, 0 ≤ rho c d m x ∧ rho c d m x ≤ 2 := fun x => by have := rho_cases h x; omega
  have bd : ∀ a b : ℤ, 0 ≤ a → a ≤ K + 2 → 0 ≤ b → b ≤ K + 2 → (a - b) ^ 2 ≤ (K + 2) ^ 2 := fun a b _ _ _ _ => by
    apply sq_le_sq' <;> omega
  have hKK : (K + 2) ^ 2 + 1 ≤ m := by nlinarith
  -- the third point is at the other end
  have farL : ∀ x a b : ℤ, 1 ≤ x → x < m → a ^ 2 ≤ (K + 2) ^ 2 → m ^ 2 + b ^ 2 = x ^ 2 + a ^ 2 → False := fun x a b _ _ _ _ => by
    nlinarith [sq_nonneg b]
  have farE : ∀ a b : ℤ, a ^ 2 ≤ (K + 2) ^ 2 → m ^ 2 + b ^ 2 = a ^ 2 → False := fun a b _ _ => by nlinarith [sq_nonneg b]
  have three : ∀ p ∈ P, (3 : ℤ) ≤ p := fun p hp => h.left.three hp
  have threeQ : ∀ q ∈ Q, (3 : ℤ) ≤ q := fun q hq => h.right.three hq
  have sep : ∀ p ∈ P, ∀ q ∈ Q, (q : ℤ) + 2 < p := fun p hp q hq => by exact_mod_cast h.sep p hp q hq
  have mid : ∀ p ∈ P, ∀ q ∈ Q, ∀ x, x ^ 2 + ((p : ℤ) - rho c d m x) ^ 2 = (m - x) ^ 2 + ((q : ℤ) + 2 - rho c d m x) ^ 2 → False := by
    intro p hp q hq x e
    have a1 := three p hp; have a2 := threeQ q hq; have a3 := sep p hp q hq; have a4 := h.pK p hp; have a5 := rr x
    have b1 := bd p (rho c d m x) (by omega) (by omega) (by omega) (by omega)
    have b2 := bd (q + 2) (rho c d m x) (by omega) (by omega) (by omega) (by omega)
    refine big (a := m) (b := 2 * x - m) (F := ((q : ℤ) + 2 - rho c d m x) ^ 2 - ((p : ℤ) - rho c d m x) ^ 2) (by linear_combination e) ?_ ?_ ?_
    · have : ((q : ℤ) + 2 - rho c d m x) ^ 2 < ((p : ℤ) - rho c d m x) ^ 2 := by apply sq_lt_sq' <;> omega
      omega
    · nlinarith [sq_nonneg ((p : ℤ) - rho c d m x)]
    · nlinarith [sq_nonneg ((q : ℤ) + 2 - rho c d m x)]
  cases hA with
  | left p hp =>
    have a1 := three p hp; have a4 := h.pK p hp
    cases hB with
    | left b hb =>
      have b1 := three b hb; have b4 := h.pK b hb
      cases hC with
      | left e he => apply hc; simp only [cross]; ring
      | right e he => simp only [d2] at hd; exact farE _ ((p : ℤ) - (e + 2)) (bd p b (by omega) (by omega) (by omega) (by omega)) (by linear_combination -hd)
      | run y y1 y2 => simp only [d2] at hd; exact apexEnd' h.left L h.pK hKL hp hb y1 y2 (by linear_combination -hd)
    | right b hb =>
      have b1 := threeQ b hb; have b4 := h.qK b hb; have b5 := sep p hp b hb
      cases hC with
      | left e he =>
        have e1 := three e he; have e4 := h.pK e he
        simp only [d2] at hd; exact farE _ ((p : ℤ) - (b + 2)) (bd p e (by omega) (by omega) (by omega) (by omega)) (by linear_combination hd)
      | right e he =>
        have e5 := sep p hp e he
        simp only [d2] at hd
        have e6 : ((p : ℤ) - (b + 2)) ^ 2 = ((p : ℤ) - (e + 2)) ^ 2 := by linear_combination hd
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 e6 with e7 | e7
        · apply hc; have : (b : ℤ) = e := by omega
          simp only [cross]; rw [this]; ring
        · omega
      | run y y1 y2 =>
        have := rr y
        simp only [d2] at hd
        exact farL y ((p : ℤ) - rho c d m y) ((p : ℤ) - (b + 2)) y1 y2 (bd _ _ (by omega) (by omega) (by omega) (by omega)) (by linear_combination hd)
    | run x x1 x2 =>
      have := rr x
      cases hC with
      | left e he => simp only [d2] at hd; exact apexEnd' h.left L h.pK hKL hp he x1 x2 (by linear_combination hd)
      | right e he =>
        simp only [d2] at hd
        exact farL x ((p : ℤ) - rho c d m x) ((p : ℤ) - (e + 2)) x1 x2 (bd _ _ (by omega) (by omega) (by omega) (by omega)) (by linear_combination -hd)
      | run y y1 y2 =>
        simp only [d2] at hd
        rcases lt_trichotomy x y with hh | rfl | hh
        · exact apexEnd h.left L hp x1 hh y2 (by linear_combination hd)
        · apply hc; simp only [cross]; ring
        · exact apexEnd h.left L hp y1 hh x2 (by linear_combination -hd)
  | right q hq =>
    have a1 := threeQ q hq; have a4 := h.qK q hq
    cases hB with
    | left b hb =>
      have b1 := three b hb; have b4 := h.pK b hb; have b5 := sep b hb q hq
      cases hC with
      | left e he =>
        have e5 := sep e he q hq
        simp only [d2] at hd
        have e6 : ((b : ℤ) - (q + 2)) ^ 2 = ((e : ℤ) - (q + 2)) ^ 2 := by linear_combination hd
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 e6 with e7 | e7
        · apply hc; have : (b : ℤ) = e := by omega
          simp only [cross]; rw [this]; ring
        · omega
      | right e he =>
        have e1 := threeQ e he; have e4 := h.qK e he
        simp only [d2] at hd; exact farE _ ((q : ℤ) + 2 - b) (bd q e (by omega) (by omega) (by omega) (by omega)) (by linear_combination hd)
      | run y y1 y2 =>
        have := rr y
        simp only [d2] at hd
        exact farL (m - y) ((q : ℤ) + 2 - rho c d m y) ((q : ℤ) + 2 - b) (by omega) (by omega) (bd _ _ (by omega) (by omega) (by omega) (by omega)) (by linear_combination hd)
    | right b hb =>
      have b1 := threeQ b hb; have b4 := h.qK b hb
      cases hC with
      | left e he => simp only [d2] at hd; exact farE _ ((q : ℤ) + 2 - e) (bd q b (by omega) (by omega) (by omega) (by omega)) (by linear_combination -hd)
      | right e he => apply hc; simp only [cross]; ring
      | run y y1 y2 =>
        simp only [d2] at hd
        exact apexEnd' h.right R qK' hKR hq hb (x := m - y) (by omega) (by omega) (by simp only [sub_sub_cancel]; linear_combination -hd)
    | run x x1 x2 =>
      have := rr x
      cases hC with
      | left e he =>
        have e1 := three e he; have e4 := h.pK e he
        simp only [d2] at hd
        exact farL (m - x) ((q : ℤ) + 2 - rho c d m x) ((q : ℤ) + 2 - e) (by omega) (by omega) (bd _ _ (by omega) (by omega) (by omega) (by omega)) (by linear_combination -hd)
      | right e he =>
        simp only [d2] at hd
        exact apexEnd' h.right R qK' hKR hq he (x := m - x) (by omega) (by omega) (by simp only [sub_sub_cancel]; linear_combination hd)
      | run y y1 y2 =>
        simp only [d2] at hd
        rcases lt_trichotomy x y with hh | rfl | hh
        · exact apexEnd h.right R hq (x := m - y) (y := m - x) (by omega) (by omega) (by omega)
            (by simp only [sub_sub_cancel]; linear_combination -hd)
        · apply hc; simp only [cross]; ring
        · exact apexEnd h.right R hq (x := m - x) (y := m - y) (by omega) (by omega) (by omega)
            (by simp only [sub_sub_cancel]; linear_combination hd)
  | run x x1 x2 =>
    cases hB with
    | left b hb =>
      cases hC with
      | left e he =>
        simp only [d2] at hd
        obtain rfl := apexRun' h.left L hb he x1 x2 (by linear_combination hd)
        apply hc; simp only [cross]; ring
      | right e he => simp only [d2] at hd; exact mid b hb e he x (by linear_combination hd)
      | run y y1 y2 => simp only [d2] at hd; exact apexRun h.left L h.pK hKL (by omega) hb x1 x2 y1 y2 (by linear_combination hd)
    | right b hb =>
      cases hC with
      | left e he => simp only [d2] at hd; exact mid e he b hb x (by linear_combination -hd)
      | right e he =>
        simp only [d2] at hd
        obtain rfl := apexRun' h.right R hb he (x := m - x) (by omega) (by omega) (by simp only [sub_sub_cancel]; linear_combination hd)
        apply hc; simp only [cross]; ring
      | run y y1 y2 =>
        simp only [d2] at hd
        exact apexRun h.right R qK' hKR (by omega) hb (x := m - x) (y := m - y) (by omega) (by omega) (by omega) (by omega)
          (by simp only [sub_sub_cancel]; linear_combination hd)
    | run u u1 u2 =>
      cases hC with
      | left e he => simp only [d2] at hd; exact apexRun h.left L h.pK hKL (by omega) he x1 x2 u1 u2 (by linear_combination -hd)
      | right e he =>
        simp only [d2] at hd
        exact apexRun h.right R qK' hKR (by omega) he (x := m - x) (y := m - u) (by omega) (by omega) (by omega) (by omega)
          (by simp only [sub_sub_cancel]; linear_combination -hd)
      | run v v1 v2 => exact run_apex h hc hd

lemma mem_not_iso (h : Two P Q c d m K) {A B C : Pt} (hA : Mem P Q c d m A) (hB : Mem P Q c d m B) (hC : Mem P Q c d m C) :
    ¬ IsIso A B C := by
  rintro ⟨hc, hd | hd | hd⟩
  · exact mem_apex h hA hB hC hc hd
  · exact mem_apex h hB hA hC (fun h0 => hc (by simp only [cross] at h0 ⊢; linear_combination -h0)) hd
  · exact mem_apex h hC hA hB (fun h0 => hc (by simp only [cross] at h0 ⊢; linear_combination h0)) hd

/-- **Two ends** (Paper B, Theorem 18): `T(n,k) ≥ n + |P| + |Q| - 2` for `k = K + 1` and `n = m + 1`. -/
theorem growth_two (h : Two P Q c d m K) (hK : 2 ≤ K) :
    ∃ S : Finset Pt, (∀ A ∈ S, InStrip (m + 1) (K + 1) A) ∧ IsoFree (S : Set Pt) ∧ (S.card : ℤ) + 2 = m + 1 + P.card + Q.card := by
  classical
  have hm := h.hm; have d1 := h.d1; have c1 := h.c1
  have hK4 := sq_nonneg (K + 4)
  let g₁ : ℕ → Pt := fun p => (1, (p : ℤ))
  let g₂ : ℕ → Pt := fun q => (m + 1, (q : ℤ) + 2)
  let g₃ : ℤ → Pt := fun x => (x + 1, rho c d m x)
  have i₁ : Function.Injective g₁ := fun a b e => by simpa [g₁] using e
  have i₂ : Function.Injective g₂ := fun a b e => by simpa [g₂] using e
  have i₃ : Function.Injective g₃ := fun a b e => by simpa [g₃] using (Prod.mk.inj e).1
  have mem : ∀ A ∈ (P.image g₁ ∪ Q.image g₂) ∪ (Ico 1 m).image g₃, Mem P Q c d m (A + (-1, 0)) := by
    intro A hA
    simp only [mem_union, mem_image, mem_Ico] at hA
    rcases hA with (⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩) | ⟨x, hx, rfl⟩
    · have : g₁ p + (-1, 0) = (0, (p : ℤ)) := by simp [g₁]
      rw [this]; exact Mem.left p hp
    · have : g₂ q + (-1, 0) = (m, (q : ℤ) + 2) := by simp [g₂]
      rw [this]; exact Mem.right q hq
    · have : g₃ x + (-1, 0) = (x, rho c d m x) := by simp [g₃]
      rw [this]; exact Mem.run x hx.1 hx.2
  refine ⟨(P.image g₁ ∪ Q.image g₂) ∪ (Ico 1 m).image g₃, ?_, ?_, ?_⟩
  · intro A hA
    simp only [mem_union, mem_image, mem_Ico] at hA
    rcases hA with (⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩) | ⟨x, hx, rfl⟩
    · have := h.pK p hp; simp only [g₁, InStrip]; omega
    · have := h.qK q hq; simp only [g₂, InStrip]; omega
    · have := rho_cases h x; simp only [g₃, InStrip]; omega
  · intro A hA B hB C hC hi
    exact mem_not_iso h (mem A hA) (mem B hB) (mem C hC) ((isIso_translate A B C (-1, 0)).2 hi)
  · have e1 : Disjoint (P.image g₁) (Q.image g₂) := by
      rw [disjoint_left]; intro A h1 h2
      simp only [mem_image] at h1 h2
      obtain ⟨p, -, rfl⟩ := h1; obtain ⟨q, -, e⟩ := h2
      have := (Prod.mk.inj e).1; omega
    have e2 : Disjoint (P.image g₁ ∪ Q.image g₂) ((Ico 1 m).image g₃) := by
      rw [disjoint_left]; intro A h1 h2
      simp only [mem_union, mem_image, mem_Ico] at h1 h2
      obtain ⟨x, hx, rfl⟩ := h2
      rcases h1 with ⟨p, -, e⟩ | ⟨p, -, e⟩ <;> · have := (Prod.mk.inj e).1; omega
    rw [card_union_of_disjoint e2, card_union_of_disjoint e1, card_image_of_injective _ i₁, card_image_of_injective _ i₂,
      card_image_of_injective _ i₃, Int.card_Ico]
    push_cast; rw [Int.toNat_of_nonneg (by omega)]; ring

/-- **One end** (Paper B, Theorem 18): `T(n,k) ≥ n + |P| - 1` for `k = K + 1` and all `n ≥ 1`. -/
theorem growth (hP : End P c) (hc : 1 ≤ c) (hK : 1 ≤ K) (pK : ∀ p ∈ P, (p : ℤ) ≤ K) (n : ℕ) (hn : 1 ≤ n) :
    ∃ S : Finset Pt, (∀ A ∈ S, InStrip (n : ℤ) (K + 1) A) ∧ IsoFree (S : Set Pt) ∧ S.card + 1 = n + P.card := by
  classical
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = 2 * c + 2 * 1 + 2 * (K + 4) ^ 2 + n := ⟨_, rfl⟩
  have hK4 := sq_nonneg (K + 4)
  have h : Two P ∅ c 1 m K := ⟨hP, ⟨by simp, by simp, by simp, by simp⟩, by simp, pK, by simp, hc, le_rfl, by omega, by omega⟩
  let g₁ : ℕ → Pt := fun p => (1, (p : ℤ))
  let g₃ : ℤ → Pt := fun x => (x + 1, rho c 1 m x)
  have i₁ : Function.Injective g₁ := fun a b e => by simpa [g₁] using e
  have i₃ : Function.Injective g₃ := fun a b e => by simpa [g₃] using (Prod.mk.inj e).1
  have mem : ∀ A ∈ P.image g₁ ∪ (Ico 1 (n : ℤ)).image g₃, Mem P ∅ c 1 m (A + (-1, 0)) := by
    intro A hA
    simp only [mem_union, mem_image, mem_Ico] at hA
    rcases hA with ⟨p, hp, rfl⟩ | ⟨x, hx, rfl⟩
    · have : g₁ p + (-1, 0) = (0, (p : ℤ)) := by simp [g₁]
      rw [this]; exact Mem.left p hp
    · have : g₃ x + (-1, 0) = (x, rho c 1 m x) := by simp [g₃]
      rw [this]; exact Mem.run x hx.1 (by omega)
  refine ⟨P.image g₁ ∪ (Ico 1 (n : ℤ)).image g₃, ?_, ?_, ?_⟩
  · intro A hA
    simp only [mem_union, mem_image, mem_Ico] at hA
    rcases hA with ⟨p, hp, rfl⟩ | ⟨x, hx, rfl⟩
    · have := pK p hp; simp only [g₁, InStrip]; omega
    · have := rho_cases h x; simp only [g₃, InStrip]; omega
  · intro A hA B hB C hC hi
    exact mem_not_iso h (mem A hA) (mem B hB) (mem C hC) ((isIso_translate A B C (-1, 0)).2 hi)
  · have e2 : Disjoint (P.image g₁) ((Ico 1 (n : ℤ)).image g₃) := by
      rw [disjoint_left]; intro A h1 h2
      simp only [mem_image, mem_Ico] at h1 h2
      obtain ⟨x, hx, rfl⟩ := h2; obtain ⟨p, -, e⟩ := h1
      have := (Prod.mk.inj e).1; omega
    rw [card_union_of_disjoint e2, card_image_of_injective _ i₁, card_image_of_injective _ i₃, Int.card_Ico]
    omega

/-- The two-ended set for all large `n`. -/
theorem growth_two_eventually (hP : End P c) (hQ : End Q d) (hc : 1 ≤ c) (hd : 1 ≤ d) (hK : 2 ≤ K) (sep : ∀ p ∈ P, ∀ q ∈ Q, q + 2 < p)
    (pK : ∀ p ∈ P, (p : ℤ) ≤ K) (qK : ∀ q ∈ Q, (q : ℤ) + 2 ≤ K) : ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
    ∃ S : Finset Pt, (∀ A ∈ S, InStrip (n : ℤ) (K + 1) A) ∧ IsoFree (S : Set Pt) ∧ S.card + 2 = n + P.card + Q.card := by
  refine ⟨(2 * c + 2 * d + 2 * (K + 4) ^ 2 + 1).toNat, fun n hn => ?_⟩
  obtain ⟨S, h1, h2, h3⟩ := growth_two (m := (n : ℤ) - 1) ⟨hP, hQ, sep, pK, qK, hc, hd, by omega, by omega⟩ hK
  exact ⟨S, fun A hA => by simpa using h1 A hA, h2, by omega⟩

end Growth
end IsoStrip
