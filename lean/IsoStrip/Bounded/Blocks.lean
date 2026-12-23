import IsoStrip.Bounded.Main

/-!
# The block structure (Paper B, Theorem 8)

A subset of `[1,n] × [0,k)` with at least `n` points and without triangles of type (α) consists of a bounded number of
blocks. Each block is a single column, or all its columns have exactly one point; and in each block the content of a
column depends only on the column modulo a period that depends only on `k`.
-/

open Finset

namespace IsoStrip
namespace Blocks

/-- Column `x` has exactly one point. -/
def Single (S : Set Pt) (x : ℤ) : Prop := ∃ y, (x, y) ∈ S ∧ ∀ y', (x, y') ∈ S → y' = y

variable {S : Set Pt}

lemma even_gap (hS : AlphaFree S) {y p q : ℤ} (hpq : p < q) (hs : ∀ x, p ≤ x → x ≤ q → Single S x)
    (hp : (p, y) ∈ S) (hq : (q, y) ∈ S) {m : ℤ} (hm : p + q = 2 * m) : (m, y) ∈ S := by
  obtain ⟨y', h1, -⟩ := hs m (by omega) (by omega)
  by_cases h : y' = y
  · rwa [h] at h1
  · exact absurd h1 (hS p q m y y' (by omega) hm h hp hq)

/-- Consecutive gaps of a row in an interval of one-point columns are equal. -/
lemma next_gap (hS : AlphaFree S) {y p p' q : ℤ} (h1 : p < p') (h2 : p' < q) (hs : ∀ x, p ≤ x → x ≤ q → Single S x)
    (hp : (p, y) ∈ S) (hp' : (p', y) ∈ S) (hq : (q, y) ∈ S) (n1 : ∀ x, p < x → x < p' → (x, y) ∉ S)
    (n2 : ∀ x, p' < x → x < q → (x, y) ∉ S) : q = p' + (p' - p) := by
  have o1 : (p + p') % 2 = 1 := by
    by_contra hh
    exact n1 ((p + p') / 2) (by omega) (by omega) (even_gap hS h1 (fun x a b => hs x a (by omega)) hp hp' (by omega))
  have o2 : (p' + q) % 2 = 1 := by
    by_contra hh
    exact n2 ((p' + q) / 2) (by omega) (by omega) (even_gap hS h2 (fun x a b => hs x (by omega) b) hp' hq (by omega))
  have m := even_gap hS (h1.trans h2) hs hp hq (m := (p + q) / 2) (by omega)
  rcases lt_trichotomy ((p + q) / 2) p' with h | h | h
  · exact absurd m (n1 _ (by omega) h)
  · omega
  · exact absurd m (n2 _ h (by omega))

lemma exists_next {y p z : ℤ} (h : p < z) (hz : (z, y) ∈ S) :
    ∃ q, p < q ∧ q ≤ z ∧ (q, y) ∈ S ∧ ∀ x, p < x → x < q → (x, y) ∉ S := by
  obtain ⟨q, ⟨h1, h2⟩, h3⟩ := Int.exists_least_of_bdd (P := fun q => p < q ∧ (q, y) ∈ S) ⟨p, fun _ h => h.1.le⟩ ⟨z, h, hz⟩
  exact ⟨q, h1, h3 z ⟨h, hz⟩, h2, fun x a b c => by have := h3 x ⟨a, c⟩; omega⟩

/-- Paper B, Lemma 6: in an interval of one-point columns each row is an arithmetic progression. -/
lemma ap_of_run (hS : AlphaFree S) {y z z' : ℤ} (hz : z < z') (hs : ∀ x, z ≤ x → x ≤ z' → Single S x)
    (h1 : (z, y) ∈ S) (h2 : (z', y) ∈ S) :
    ∃ d : ℕ, 1 ≤ d ∧ ∀ w, z ≤ w → w ≤ z' → ((w, y) ∈ S ↔ (d : ℤ) ∣ w - z) := by
  obtain ⟨q, q1, q2, q3, q4⟩ := exists_next hz h2
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = q - z := ⟨(q - z).toNat, by omega⟩
  have d1 : 1 ≤ d := by omega
  have T : ∀ j : ℕ, z + (j + 1) * d ≤ z' → (z + j * d, y) ∈ S ∧ (z + (j + 1) * d, y) ∈ S ∧
      ∀ x, z + j * d < x → x < z + (j + 1) * d → (x, y) ∉ S := by
    intro j
    induction j with
    | zero =>
      intro _
      have e : z + (((0 : ℕ) : ℤ) + 1) * d = q := by push_cast; omega
      have e0 : z + ((0 : ℕ) : ℤ) * d = z := by push_cast; omega
      rw [e, e0]; exact ⟨h1, q3, q4⟩
    | succ j ih =>
      intro hj
      push_cast at hj ⊢
      have e : z + ((j : ℤ) + 1 + 1) * d = z + (j + 1) * d + d := by ring
      have e0 : z + ((j : ℤ) + 1) * d = z + j * d + d := by ring
      obtain ⟨a, b, c⟩ := ih (by omega)
      have j0 : 0 ≤ (j : ℤ) * d := by positivity
      obtain ⟨r, r1, r2, r3, r4⟩ := exists_next (show z + ((j : ℤ) + 1) * d < z' by omega) h2
      have := next_gap hS (by omega) r1 (fun x a b => hs x (by omega) (by omega)) a b r3 c r4
      have : r = z + ((j : ℤ) + 1 + 1) * d := by omega
      subst this
      exact ⟨b, r3, r4⟩
  refine ⟨d, d1, fun w w1 w2 => ⟨fun hw => ?_, ?_⟩⟩
  · rcases w1.eq_or_lt with rfl | w1
    · simp
    obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = (w - z - 1) / d :=
      ⟨((w - z - 1) / d).toNat, Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) (by omega))⟩
    have k1 := Int.emod_add_mul_ediv (w - z - 1) d
    have k2 := Int.emod_nonneg (w - z - 1) (show (d : ℤ) ≠ 0 by omega)
    have k3 := Int.emod_lt_of_pos (w - z - 1) (show (0 : ℤ) < d by omega)
    rw [← hj] at k1
    have e0 : ((j : ℤ) + 1) * d = d * j + d := by ring
    have e1 : (j : ℤ) * d = d * j := by ring
    by_cases hc : z + ((j : ℤ) + 1) * d ≤ z'
    · have := (T j hc).2.2 w (by omega)
      have : ¬ w < z + ((j : ℤ) + 1) * d := fun hh => this hh hw
      exact ⟨(j : ℤ) + 1, by linarith [show w - z = ((j : ℤ) + 1) * d by omega, mul_comm ((j : ℤ) + 1) (d : ℤ)]⟩
    · exfalso
      rcases Nat.eq_zero_or_pos j with j0 | j0
      · subst j0; push_cast at *; exact q4 w w1 (by omega) hw
      · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        push_cast at *
        have e2 : ((i : ℤ) + 1) * d = i * d + d := by ring
        have i0 : 0 ≤ (i : ℤ) * d := by positivity
        obtain ⟨a, b, c⟩ := T i (by omega)
        obtain ⟨r, r1, r2, r3, r4⟩ := exists_next (show z + ((i : ℤ) + 1) * d < w by omega) hw
        have := next_gap hS (by omega) r1 (fun x a b => hs x (by omega) (by omega)) a b r3 c r4
        omega
  · rintro ⟨j, hj⟩
    have j0 : 0 ≤ j := by by_contra hh; nlinarith
    obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le j0
    rcases Nat.eq_zero_or_pos i with i0 | i0
    · subst i0; have : w = z := by push_cast at hj; omega
      rw [this]; exact h1
    · obtain ⟨l, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
      push_cast at hj
      have : z + ((l : ℤ) + 1) * d = w := by linarith
      have t := (T l (by omega)).2.1
      rwa [this] at t

/-! ### Partitions of a long interval into progressions -/

/-- The scales of the pigeonhole argument. -/
def sc (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | t + 1 => k * (sc k t).factorial + sc k t

lemma sc_le (k : ℕ) {s t : ℕ} (h : s ≤ t) : sc k s ≤ sc k t := by
  induction t, h using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ih => exact ih.trans (Nat.le_add_left _ _)

/-- The period. -/
def per (k : ℕ) : ℕ := (2 * k + 1) * (sc k k).factorial

lemma per_pos (k : ℕ) : 0 < per k := Nat.mul_pos (by omega) (Nat.factorial_pos _)

lemma scale {k : ℕ} (R : Finset ℤ) (hR : #R ≤ k) (D : ℤ → ℕ) :
    ∃ t ≤ k, ∀ y ∈ R, D y ≤ sc k t ∨ sc k (t + 1) < D y := by
  by_contra hh
  push Not at hh
  have : ∀ t ≤ k + 1, t ≤ #(R.filter fun y => D y ≤ sc k t) := by
    intro t
    induction t with
    | zero => intro _; exact Nat.zero_le _
    | succ t ih =>
      intro ht
      obtain ⟨y, hy, h1, h2⟩ := hh t (by omega)
      refine (ih (by omega)).trans_lt (card_lt_card ⟨fun x hx => ?_, fun hs => ?_⟩)
      · rw [mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans (sc_le k (Nat.le_succ t))⟩
      · have := hs (mem_filter.2 ⟨hy, h2⟩)
        rw [mem_filter] at this; omega
  have a := this (k + 1) le_rfl
  have b := card_filter_le R (fun y => D y ≤ sc k (k + 1))
  omega

/-- Paper B, Lemma 7: a long interval that is partitioned into at most `k` progressions is periodic with period `per k`. -/
lemma cover {k : ℕ} {R : Finset ℤ} (hR : #R ≤ k) {P : ℤ → ℤ → Prop} {a b : ℤ}
    (h1 : ∀ w, a ≤ w → w ≤ b → ∃ y ∈ R, P w y) (h2 : ∀ w y y', a ≤ w → w ≤ b → P w y → P w y' → y = y')
    (h3 : ∀ y ∈ R, (∃ w, a ≤ w ∧ w ≤ b ∧ P w y) → ∃ d : ℕ, 1 ≤ d ∧ ∃ r : ℤ, ∀ w, a ≤ w → w ≤ b → (P w y ↔ (d : ℤ) ∣ w - r))
    {x x' : ℤ} (xa : a ≤ x) (xb : x ≤ b) (xa' : a ≤ x') (xb' : x' ≤ b) (hx : (per k : ℤ) ∣ x - x') {y : ℤ} (hy : P x y) (hyR : y ∈ R) :
    P x' y := by
  classical
  by_cases hlen : b - a < per k
  · have : x - x' = 0 := Int.eq_zero_of_abs_lt_dvd hx (abs_lt.2 ⟨by omega, by omega⟩)
    have : x = x' := by omega
    rwa [← this]
  have h3' : ∀ y, ∃ d : ℕ, ∃ r : ℤ, y ∈ R → (∃ w, a ≤ w ∧ w ≤ b ∧ P w y) →
      1 ≤ d ∧ ∀ w, a ≤ w → w ≤ b → (P w y ↔ (d : ℤ) ∣ w - r) := by
    intro y
    by_cases hc : y ∈ R ∧ ∃ w, a ≤ w ∧ w ≤ b ∧ P w y
    · obtain ⟨d, d1, r, hr⟩ := h3 y hc.1 hc.2; exact ⟨d, r, fun _ _ => ⟨d1, hr⟩⟩
    · exact ⟨0, 0, fun u v => absurd ⟨u, v⟩ hc⟩
  choose D r hD using h3'
  obtain ⟨t, htk, ht⟩ := scale R hR D
  obtain ⟨F, hF⟩ : ∃ F, (sc k t).factorial = F := ⟨_, rfl⟩
  have F0 : 0 < F := hF ▸ Nat.factorial_pos _
  have hFk : F ∣ (sc k k).factorial := hF ▸ Nat.factorial_dvd_factorial (sc_le k htk)
  have small : ∀ d, 1 ≤ d → d ≤ sc k t → d ∣ F := fun d d1 d2 => hF ▸ Nat.dvd_factorial d1 d2
  have hsc : sc k (t + 1) = k * F + sc k t := by rw [← hF]; rfl
  have hlen2 : 2 * ((k : ℤ) * F) ≤ b - a := by
    have : 2 * (k * F) ≤ per k := by
      unfold per
      have := Nat.le_of_dvd (Nat.factorial_pos _) hFk
      nlinarith [Nat.mul_le_mul_left (2 * k) this, Nat.factorial_pos (sc k k)]
    have : (2 * ((k : ℤ) * F)) ≤ per k := by exact_mod_cast this
    omega
  -- the row of every column of the interval has a small difference
  have key : ∀ w, a ≤ w → w ≤ b → ∀ y ∈ R, P w y → D y ≤ sc k t := by
    intro w wa wb y hyR hy
    by_contra hbig
    have hbig' := (ht y hyR).resolve_left hbig
    obtain ⟨σ, hσ, hin⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∀ j : ℕ, j ≤ k → a ≤ w + σ * (j * F) ∧ w + σ * (j * F) ≤ b := by
      have b1 : ∀ j : ℕ, j ≤ k → (0 : ℤ) ≤ j * F ∧ (j : ℤ) * F ≤ k * F := fun j hj =>
        ⟨by positivity, by exact_mod_cast Nat.mul_le_mul_right F hj⟩
      by_cases hc : w + k * F ≤ b
      · exact ⟨1, Or.inl rfl, fun j hj => by have := b1 j hj; constructor <;> linarith⟩
      · exact ⟨-1, Or.inr rfl, fun j hj => by have := b1 j hj; constructor <;> linarith⟩
    have hrow : ∀ j : ℕ, ∃ y', j ≤ k → y' ∈ R ∧ P (w + σ * (j * F)) y' := by
      intro j
      by_cases hj : j ≤ k
      · obtain ⟨y', u, v⟩ := h1 _ (hin j hj).1 (hin j hj).2; exact ⟨y', fun _ => ⟨u, v⟩⟩
      · exact ⟨0, fun h => absurd h hj⟩
    choose g hg using hrow
    have glarge : ∀ j ≤ k, sc k (t + 1) < D (g j) := by
      intro j hj
      obtain ⟨u, v⟩ := hg j hj
      refine (ht _ u).resolve_left fun hs => ?_
      obtain ⟨e1, e2⟩ := hD (g j) u ⟨_, (hin j hj).1, (hin j hj).2, v⟩
      have hdF : (D (g j) : ℤ) ∣ F := Int.natCast_dvd_natCast.2 (small _ e1 hs)
      have := (e2 _ (hin j hj).1 (hin j hj).2).1 v
      have : (D (g j) : ℤ) ∣ w - r (g j) := by
        have h' := dvd_sub this ((hdF.mul_left (j : ℤ)).mul_left σ)
        have e : w + σ * (j * F) - r (g j) - σ * (j * F) = w - r (g j) := by ring
        rwa [e] at h'
      have := h2 w _ _ wa wb ((e2 w wa wb).2 this) hy
      rw [this] at hs; exact hbig hs
    obtain ⟨i, hi, j, hj, hij, hgij⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (s := range (k + 1)) (t := R)
      (by rw [card_range]; omega) (f := g) (fun j hj => (hg j (by rw [coe_range, Set.mem_Iio] at hj; omega)).1)
    rw [mem_range] at hi hj
    obtain ⟨u, v⟩ := hg i (by omega)
    obtain ⟨u', v'⟩ := hg j (by omega)
    obtain ⟨e1, e2⟩ := hD (g i) u ⟨_, (hin i (by omega)).1, (hin i (by omega)).2, v⟩
    rw [← hgij] at v'
    have d1 := (e2 _ (hin i (by omega)).1 (hin i (by omega)).2).1 v
    have d2 := (e2 _ (hin j (by omega)).1 (hin j (by omega)).2).1 v'
    have d3 := dvd_sub d1 d2
    have e : w + σ * (i * F) - r (g i) - (w + σ * (j * F) - r (g i)) = σ * (((i : ℤ) - j) * F) := by ring
    rw [e] at d3
    have d4 : (D (g i) : ℤ) ∣ ((i : ℤ) - j) * F := by
      rcases hσ with rfl | rfl
      · simpa using d3
      · simpa using d3
    have gl := glarge i (by omega)
    have F0' : (0 : ℤ) < F := by exact_mod_cast F0
    have : ((i : ℤ) - j) * F = 0 := by
      refine Int.eq_zero_of_abs_lt_dvd d4 ?_
      rw [abs_mul, abs_of_pos F0']
      have a1 : |(i : ℤ) - j| ≤ k := abs_le.2 ⟨by omega, by omega⟩
      have a2 : |(i : ℤ) - j| * F ≤ k * F := mul_le_mul_of_nonneg_right a1 F0'.le
      have a3 : (k : ℤ) * F < D (g i) := by
        have : k * F < D (g i) := by omega
        exact_mod_cast this
      omega
    rcases mul_eq_zero.1 this with h0 | h0
    · exact hij (by omega)
    · omega
  obtain ⟨e1, e2⟩ := hD y hyR ⟨x, xa, xb, hy⟩
  have hd : (D y : ℤ) ∣ per k := by
    refine Int.natCast_dvd_natCast.2 (((small _ e1 (key x xa xb y hyR hy)).trans hFk).trans ?_)
    exact Dvd.intro_left _ rfl
  refine (e2 x' xa' xb').2 ?_
  have := dvd_sub ((e2 x xa xb).1 hy) (hd.trans hx)
  have e : x - r y - (x - x') = x' - r y := by ring
  rwa [e] at this

/-! ### Cutting an interval at a finite set -/

lemma cut (Q : Finset ℤ) : ∀ n : ℤ, 0 ≤ n → (∀ x ∈ Q, 1 ≤ x ∧ x ≤ n) → ∃ t : ℕ → ℤ, t 0 = 0 ∧ (∀ i, 2 * #Q + 1 ≤ i → t i = n) ∧
    (∀ i, t i ≤ t (i + 1)) ∧ ∀ i, t (i + 1) = t i + 1 ∨ ∀ x, t i < x → x ≤ t (i + 1) → x ∉ Q := by
  induction Q using Finset.induction_on_max with
  | empty =>
    intro n hn _
    refine ⟨fun i => if i = 0 then 0 else n, by simp, fun i hi => ?_, fun i => ?_, fun i => Or.inr fun _ _ _ => by simp⟩
    · have : i ≠ 0 := by omega
      simp [this]
    · by_cases h : i = 0 <;> simp [h, hn]
  | insert m Q hm ih =>
    intro n hn hQ
    have hmn := hQ m (mem_insert_self _ _)
    have hmQ : m ∉ Q := fun h => lt_irrefl _ (hm m h)
    obtain ⟨t, t0, tn, tm, tb⟩ := ih (m - 1) (by omega) fun x hx => by
      have := hQ x (mem_insert_of_mem hx); have := hm x hx; omega
    rw [card_insert_of_notMem hmQ]
    obtain ⟨c, hc⟩ : ∃ c, 2 * #Q + 1 = c := ⟨_, rfl⟩
    rw [hc] at tn
    have tc := tn c le_rfl
    have mono : ∀ i j, i ≤ j → t i ≤ t j := fun i j hj => by
      induction j, hj using Nat.le_induction with
      | base => exact le_rfl
      | succ j _ ih => exact ih.trans (tm j)
    obtain ⟨u, u1, u2, u3⟩ : ∃ u : ℕ → ℤ, (∀ i ≤ c, u i = t i) ∧ u (c + 1) = m ∧ ∀ i, c + 2 ≤ i → u i = n := by
      refine ⟨fun i => if i ≤ c then t i else if i = c + 1 then m else n, fun i hi => by simp [hi], by simp, fun i hi => ?_⟩
      have h1 : ¬ i ≤ c := by omega
      have h2 : i ≠ c + 1 := by omega
      simp [h1, h2]
    refine ⟨u, by rw [u1 0 (by omega), t0], fun i hi => u3 i (by omega), fun i => ?_, fun i => ?_⟩
    · rcases Nat.lt_trichotomy i c with h | h | h
      · rw [u1 i h.le, u1 (i + 1) h]; exact tm i
      · rw [h, u1 c le_rfl, u2]; omega
      · rw [u3 (i + 1) (by omega)]
        rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h) with h | h
        · rw [← h]; change u (c + 1) ≤ n; rw [u2]; exact hmn.2
        · rw [u3 i h]
    · rcases Nat.lt_trichotomy i c with h | h | h
      · rw [u1 i h.le, u1 (i + 1) h]
        refine (tb i).imp id fun hb x x1 x2 hx => ?_
        rcases mem_insert.1 hx with rfl | hx
        · have := mono (i + 1) c h; omega
        · exact hb x x1 x2 hx
      · rw [h, u1 c le_rfl, u2]; left; omega
      · right
        rw [u3 (i + 1) (by omega)]
        intro x x1 x2 hx
        have hi : m ≤ u i := by
          rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h) with h | h
          · rw [← h]; exact u2.ge
          · rw [u3 i h]; exact hmn.2
        rcases mem_insert.1 hx with rfl | hx
        · omega
        · have := hm x hx; omega

/-- Points that are pairwise separated by `Q`. -/
lemma card_sep {A Q : Finset ℤ} (h : ∀ x ∈ A, ∀ x' ∈ A, x < x' → ∃ q ∈ Q, x < q ∧ q < x') : #A ≤ #Q + 1 := by
  rw [← card_range (#Q + 1)]
  refine card_le_card_of_injOn (fun x => #(Q.filter (· < x))) (fun x _ => ?_) fun x hx x' hx' hxx => ?_
  · have := card_filter_le Q (· < x)
    simp only [coe_range, Set.mem_Iio]; omega
  · have lt : ∀ u ∈ A, ∀ v ∈ A, u < v → #(Q.filter (· < u)) < #(Q.filter (· < v)) := by
      intro u hu v hv huv
      obtain ⟨q, hq, q1, q2⟩ := h u hu v hv huv
      refine card_lt_card ⟨fun z hz => ?_, fun hs => ?_⟩
      · rw [mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.trans huv⟩
      · have := hs (mem_filter.2 ⟨hq, q2⟩); rw [mem_filter] at this; omega
    dsimp only at hxx
    rcases lt_trichotomy x x' with hh | hh | hh
    · have := lt x hx x' hx' hh; omega
    · exact hh
    · have := lt x' hx' x hx hh; omega

/-! ### The theorem -/

/-- The number of blocks. -/
def num (k C0 : ℕ) : ℕ := 2 * (4 * (k * k) * C0 + 2 * k * (4 * (k * k) * C0 + 1)) + 1

/-- A division of `(0,n]` into `B` blocks `(t i, t (i+1)]`. -/
structure Div (S : Set Pt) (B p : ℕ) (n : ℤ) (t : ℕ → ℤ) : Prop where
  zero : t 0 = 0
  last : t B = n
  mono : ∀ i, t i ≤ t (i + 1)
  kind : ∀ i < B, t (i + 1) = t i + 1 ∨ ∀ x, t i < x → x ≤ t (i + 1) → Single S x
  peri : ∀ i < B, ∀ x x' y, t i < x → x ≤ t (i + 1) → t i < x' → x' ≤ t (i + 1) → (p : ℤ) ∣ x - x' →
    (x, y) ∈ S → (x', y) ∈ S

/-- In each block with more than one column the points of a row form an arithmetic progression. -/
def Prog (S : Set Pt) (B : ℕ) (t : ℕ → ℤ) : Prop := ∀ i < B, t (i + 1) = t i + 1 ∨ ∀ y, (∃ w, t i + 1 ≤ w ∧ w ≤ t (i + 1) ∧ (w, y) ∈ S) →
  ∃ d : ℕ, 1 ≤ d ∧ ∃ r : ℤ, ∀ w, t i + 1 ≤ w → w ≤ t (i + 1) → ((w, y) ∈ S ↔ (d : ℤ) ∣ w - r)

theorem structure_prog {k C0 : ℕ} (hC0 : Doubling (2 * (k * k) + 1) C0) (n : ℕ) (S : Finset Pt)
    (hSin : ∀ P ∈ S, InStrip n k P) (hS : AlphaFree (S : Set Pt)) (hn : n ≤ #S) :
    ∃ t, Div (S : Set Pt) (num k C0) (per k) n t ∧ Prog (S : Set Pt) (num k C0) t := by
  classical
  obtain ⟨c1, c2⟩ := (alpha_bound hC0 n S hSin hS).2 hn
  obtain ⟨Q, hQ⟩ : ∃ Q, emptyCols n k S ∪ multiCols n k S = Q := ⟨_, rfl⟩
  have hQc : #Q ≤ 4 * (k * k) * C0 := by
    have := card_union_le (emptyCols n k S) (multiCols n k S)
    rw [hQ] at this; linarith
  have hQn : ∀ x ∈ Q, 1 ≤ x ∧ x ≤ n := by
    intro x hx
    rw [← hQ, mem_union, emptyCols, multiCols, mem_filter, mem_filter, mem_Icc] at hx
    rcases hx with hx | hx <;> exact hx.1
  have hsing : ∀ x : ℤ, 1 ≤ x → x ≤ n → x ∉ Q → Single (S : Set Pt) x := by
    intro x x1 x2 hx
    rw [← hQ, mem_union, emptyCols, multiCols, mem_filter, mem_filter, mem_Icc] at hx
    have : #((Ico 0 (k : ℤ)).filter (fun y => (x, y) ∈ S)) = 1 := by
      by_contra hh
      apply hx
      rcases Nat.lt_or_ge (#((Ico 0 (k : ℤ)).filter (fun y => (x, y) ∈ S))) 2 with h | h
      · exact Or.inl ⟨⟨x1, x2⟩, by omega⟩
      · exact Or.inr ⟨⟨x1, x2⟩, h⟩
    obtain ⟨y, hy⟩ := card_eq_one.1 this
    have mem : ∀ y', (x, y') ∈ S ↔ y' = y := fun y' => by
      rw [← mem_singleton, ← hy, mem_filter, mem_Ico]
      exact ⟨fun h => ⟨by have := hSin _ h; simp only [InStrip] at this; omega, h⟩, fun h => h.2⟩
    exact ⟨y, mem_coe.2 ((mem y).2 rfl), fun y' h => (mem y').1 (mem_coe.1 h)⟩
  -- the first and the last column of each row in each stretch
  let Fi : ℤ → Finset ℤ := fun y => (Icc 1 (n : ℤ)).filter fun x => x ∉ Q ∧ (x, y) ∈ S ∧
    ∀ z < x, (z, y) ∈ S → ∃ q ∈ Q, z ≤ q ∧ q ≤ x
  let La : ℤ → Finset ℤ := fun y => (Icc 1 (n : ℤ)).filter fun x => x ∉ Q ∧ (x, y) ∈ S ∧
    ∀ z, x < z → (z, y) ∈ S → ∃ q ∈ Q, x ≤ q ∧ q ≤ z
  have cF : ∀ y, #(Fi y) ≤ #Q + 1 := fun y => card_sep fun x hx x' hx' hlt => by
    simp only [Fi, mem_filter] at hx hx'
    obtain ⟨q, q0, q1, q2⟩ := hx'.2.2.2 x hlt hx.2.2.1
    refine ⟨q, q0, lt_of_le_of_ne q1 ?_, lt_of_le_of_ne q2 ?_⟩
    · rintro rfl; exact hx.2.1 q0
    · rintro rfl; exact hx'.2.1 q0
  have cL : ∀ y, #(La y) ≤ #Q + 1 := fun y => card_sep fun x hx x' hx' hlt => by
    simp only [La, mem_filter] at hx hx'
    obtain ⟨q, q0, q1, q2⟩ := hx.2.2.2 x' hlt hx'.2.2.1
    refine ⟨q, q0, lt_of_le_of_ne q1 ?_, lt_of_le_of_ne q2 ?_⟩
    · rintro rfl; exact hx.2.1 q0
    · rintro rfl; exact hx'.2.1 q0
  obtain ⟨Q1, hQ1⟩ : ∃ Q1, Q ∪ (Ico 0 (k : ℤ)).biUnion (fun y => Fi y ∪ La y) = Q1 := ⟨_, rfl⟩
  have cQ1 : 2 * #Q1 + 1 ≤ num k C0 := by
    have a1 : #((Ico 0 (k : ℤ)).biUnion (fun y => Fi y ∪ La y)) ≤ k * (2 * (#Q + 1)) := by
      refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ (2 * (#Q + 1)) fun y _ => ?_).trans ?_)
      · have := card_union_le (Fi y) (La y); have := cF y; have := cL y; omega
      · rw [Int.card_Ico, smul_eq_mul]; simp
    have a2 := card_union_le Q ((Ico 0 (k : ℤ)).biUnion (fun y => Fi y ∪ La y))
    rw [hQ1] at a2
    have a3 : k * (2 * (#Q + 1)) ≤ 2 * k * (4 * (k * k) * C0 + 1) := by
      calc k * (2 * (#Q + 1)) = 2 * k * (#Q + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    unfold num; omega
  have hQ1n : ∀ x ∈ Q1, 1 ≤ x ∧ x ≤ n := by
    intro x hx
    rw [← hQ1, mem_union, mem_biUnion] at hx
    rcases hx with hx | ⟨y, -, hx⟩
    · exact hQn x hx
    · rcases mem_union.1 hx with hx | hx <;> exact mem_Icc.1 (mem_filter.1 hx).1
  obtain ⟨t, t0, tn, tm, tb⟩ := cut Q1 n (by positivity) hQ1n
  have tge : ∀ i, 0 ≤ t i := fun i => by
    induction i with
    | zero => omega
    | succ i ih => exact ih.trans (tm i)
  have tle : ∀ i, t i ≤ n := fun i => by
    by_contra hh
    have mono : ∀ j, i ≤ j → t i ≤ t j := fun j hj => by
      induction j, hj using Nat.le_induction with
      | base => exact le_rfl
      | succ j _ ih => exact ih.trans (tm j)
    have := mono (max i (2 * #Q1 + 1)) (le_max_left _ _)
    rw [tn _ (le_max_right _ _)] at this; omega
  have sub : ∀ x, x ∉ Q1 → x ∉ Q := fun x hx h => hx (hQ1 ▸ mem_union_left _ h)
  have row : ∀ w y, (w, y) ∈ S → y ∈ Ico 0 (k : ℤ) := fun w y h => by
    have := hSin _ h; simp only [InStrip] at this; rw [mem_Ico]; omega
  have prog : ∀ i, (∀ x, t i < x → x ≤ t (i + 1) → x ∉ Q1) → ∀ y, (∃ w, t i + 1 ≤ w ∧ w ≤ t (i + 1) ∧ (w, y) ∈ S) →
      ∃ d : ℕ, 1 ≤ d ∧ ∃ r : ℤ, ∀ w, t i + 1 ≤ w → w ≤ t (i + 1) → ((w, y) ∈ S ↔ (d : ℤ) ∣ w - r) := by
    intro i hb y hw
    have g1 := tge i
    have g2 := tle (i + 1)
    have nQ : ∀ w, t i + 1 ≤ w → w ≤ t (i + 1) → w ∉ Q := fun w w1 w2 => sub w (hb w (by omega) w2)
    have hy : y ∈ Ico 0 (k : ℤ) := by obtain ⟨w, -, -, h⟩ := hw; exact row _ _ h
    obtain ⟨w0, w1, w2, hw⟩ := hw
    obtain ⟨a1, ⟨a2, a3⟩, a4⟩ := Int.exists_least_of_bdd (P := fun w => t i + 1 ≤ w ∧ (w, y) ∈ S) ⟨t i, fun _ h => by omega⟩ ⟨w0, w1, hw⟩
    obtain ⟨b1, ⟨b2, b3⟩, b4⟩ := Int.exists_greatest_of_bdd (P := fun w => w ≤ t (i + 1) ∧ (w, y) ∈ S) ⟨t (i + 1), fun _ h => h.1⟩ ⟨w0, w2, hw⟩
    have a5 := a4 w0 ⟨w1, hw⟩
    have b5 := b4 w0 ⟨w2, hw⟩
    have nF : a1 ∉ Fi y := fun h => hb a1 (by omega) (by omega) (hQ1 ▸ mem_union_right _ (mem_biUnion.2 ⟨y, hy, mem_union_left _ h⟩))
    have nL : b1 ∉ La y := fun h => hb b1 (by omega) (by omega) (hQ1 ▸ mem_union_right _ (mem_biUnion.2 ⟨y, hy, mem_union_right _ h⟩))
    simp only [Fi, mem_filter, not_and, not_forall, not_exists, mem_Icc] at nF
    simp only [La, mem_filter, not_and, not_forall, not_exists, mem_Icc] at nL
    obtain ⟨z, z1, z2, z3⟩ := nF ⟨by omega, by omega⟩ (nQ a1 a2 (by omega)) a3
    obtain ⟨z', z1', z2', z3'⟩ := nL ⟨by omega, by omega⟩ (nQ b1 (by omega) b2) b3
    have zi : z < t i + 1 := by by_contra hh; have := a4 z ⟨by omega, z2⟩; omega
    have zi' : t (i + 1) < z' := by by_contra hh; have := b4 z' ⟨by omega, z2'⟩; omega
    have s1 := hSin _ z2
    have s2 := hSin _ z2'
    simp only [InStrip] at s1 s2
    obtain ⟨d, d1, hd⟩ := ap_of_run hS (show z < z' by omega) (fun w u v => hsing w (by omega) (by omega) fun hq => by
      rcases lt_or_ge w (t i + 1) with h | h
      · exact z3 w hq u (by omega)
      · rcases lt_or_ge (t (i + 1)) w with h' | h'
        · exact z3' w hq (by omega) v
        · exact nQ w h h' hq) z2 z2'
    exact ⟨d, d1, z, fun w u v => hd w (by omega) (by omega)⟩
  refine ⟨t, ⟨t0, tn _ cQ1, tm, fun i _ => (tb i).imp id fun hb x x1 x2 => ?_, fun i _ x x' y x1 x2 x1' x2' hxx hxy => ?_⟩, fun i _ => (tb i).imp id fun hb y hw => prog i hb y hw⟩
  · exact hsing x (by have := tge i; omega) (x2.trans (tle _)) (sub x (hb x x1 x2))
  rcases tb i with hb | hb
  · obtain rfl : x = x' := by omega
    exact hxy
  -- a block of one-point columns
  have g1 := tge i
  have g2 := tle (i + 1)
  have nQ : ∀ w, t i + 1 ≤ w → w ≤ t (i + 1) → w ∉ Q := fun w w1 w2 => sub w (hb w (by omega) w2)
  refine cover (k := k) (R := Ico 0 (k : ℤ)) (by rw [Int.card_Ico]; simp) (P := fun w y => (w, y) ∈ (S : Set Pt)) (a := t i + 1) (b := t (i + 1))
    (fun w w1 w2 => ?_) (fun w y y' w1 w2 h h' => ?_) (fun y hy hw => ?_) (by omega) x2 (by omega) x2' hxx hxy (row _ _ hxy)
  · obtain ⟨y, h, -⟩ := hsing w (by omega) (by omega) (nQ w w1 w2)
    exact ⟨y, row _ _ h, h⟩
  · obtain ⟨y0, -, h0⟩ := hsing w (by omega) (by omega) (nQ w w1 w2)
    rw [h0 _ h, h0 _ h']
  · exact prog i hb y hw

/-- The structure theorem (Paper B, Theorem 8). -/
theorem structure_thm {k C0 : ℕ} (hC0 : Doubling (2 * (k * k) + 1) C0) (n : ℕ) (S : Finset Pt)
    (hSin : ∀ P ∈ S, InStrip n k P) (hS : AlphaFree (S : Set Pt)) (hn : n ≤ #S) :
    ∃ t, Div (S : Set Pt) (num k C0) (per k) n t :=
  (structure_prog hC0 n S hSin hS hn).imp fun _ h => h.1

end Blocks
end IsoStrip
