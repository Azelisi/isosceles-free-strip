import Mathlib.Tactic

/-!
# Back-and-forth for linear inequalities and congruences

`Eqv A C M v w`: the integer vectors `v`, `w` satisfy the same inequalities `0 < a • v + c` with `|a i| ≤ A`,
`|c| ≤ C`, and are congruent modulo `M`. If `v`, `w` are equivalent for larger, explicit parameters, then every
further coordinate `x` of `v` has a partner `y` for `w`. This replaces quantifier elimination in Presburger arithmetic and
gives explicit bounds.
-/

namespace IsoStrip
namespace Back

open Finset

/-- The value of the affine form `a • v + c`. -/
def lin {d : ℕ} (a : Fin d → ℤ) (c : ℤ) (v : Fin d → ℤ) : ℤ := ∑ i, a i * v i + c

structure Eqv {d : ℕ} (A C M : ℕ) (v w : Fin d → ℤ) : Prop where
  pos : ∀ (a : Fin d → ℤ) (c : ℤ), (∀ i, |a i| ≤ A) → |c| ≤ C → (0 < lin a c v ↔ 0 < lin a c w)
  mod : ∀ i, (M : ℤ) ∣ v i - w i

variable {d : ℕ} {A C M : ℕ} {v w : Fin d → ℤ}

lemma Eqv.symm (h : Eqv A C M v w) : Eqv A C M w v :=
  ⟨fun a c ha hc => (h.pos a c ha hc).symm, fun i => by have := h.mod i; rw [← dvd_neg, neg_sub]; exact this⟩

lemma Eqv.mono (h : Eqv A C M v w) {A' C' M' : ℕ} (hA : A' ≤ A) (hC : C' ≤ C) (hM : M' ∣ M) : Eqv A' C' M' v w :=
  ⟨fun a c ha hc => h.pos a c (fun i => (ha i).trans (by exact_mod_cast hA)) (hc.trans (by exact_mod_cast hC)),
    fun i => (Int.natCast_dvd_natCast.2 hM).trans (h.mod i)⟩

lemma lin_smul (l : ℤ) (a : Fin d → ℤ) (c : ℤ) (v : Fin d → ℤ) : lin (fun i => l * a i) (l * c) v = l * lin a c v := by
  simp only [lin, mul_add, mul_sum, mul_assoc]

lemma lin_sub (a b : Fin d → ℤ) (c e : ℤ) (v : Fin d → ℤ) :
    lin (fun i => a i - b i) (c - e) v = lin a c v - lin b e v := by
  simp only [lin, sub_mul, sum_sub_distrib]; ring

lemma lin_const (a : Fin d → ℤ) (c e : ℤ) (v : Fin d → ℤ) : lin a (c + e) v = lin a c v + e := by
  simp only [lin]; ring

lemma lin_snoc (a : Fin (d + 1) → ℤ) (c : ℤ) (v : Fin d → ℤ) (x : ℤ) :
    lin a c (Fin.snoc v x) = lin (fun i => a i.castSucc) c v + a (Fin.last d) * x := by
  simp only [lin, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]; ring

lemma lin_mod (h : ∀ i, (M : ℤ) ∣ v i - w i) (a : Fin d → ℤ) (c : ℤ) : (M : ℤ) ∣ lin a c v - lin a c w := by
  have : lin a c v - lin a c w = ∑ i, a i * (v i - w i) := by
    simp only [lin, mul_sub, sum_sub_distrib]; ring
  rw [this]; exact dvd_sum fun i _ => (h i).mul_left _

lemma abs_lin_le {D E : ℤ} {a : Fin d → ℤ} {c : ℤ} (ha : ∀ i, |a i| ≤ D) (hc : |c| ≤ E) (w : Fin d → ℤ) :
    |lin a c w| ≤ D * ∑ i, |w i| + E := by
  unfold lin
  refine (abs_add_le _ _).trans (add_le_add ((abs_sum_le_sum_abs _ _).trans ?_) hc)
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul]; exact mul_le_mul_of_nonneg_right (ha i) (abs_nonneg _)

/-- One more coordinate, with a bound for the partner. -/
theorem back_bdd (hA : 1 ≤ A) (hM : 1 ≤ M)
    (h : Eqv (2 * (A.factorial * A)) (2 * (A.factorial * C + 1) + A.factorial * M) (A.factorial * M) v w) (x : ℤ) :
    ∃ y, Eqv A C M (Fin.snoc v x : Fin (d + 1) → ℤ) (Fin.snoc w y) ∧
      |y| ≤ A.factorial * A * ∑ i, |w i| + (A.factorial * C + 1) + A.factorial * M := by
  obtain ⟨L, hL⟩ : ∃ L, A.factorial = L := ⟨_, rfl⟩
  have hL0 : 0 < L := hL ▸ A.factorial_pos
  have hdiv : ∀ b : ℕ, 1 ≤ b → b ≤ A → b ∣ L := fun b h1 h2 => hL ▸ Nat.dvd_factorial h1 h2
  rw [hL] at h
  have hL0' : (0 : ℤ) < L := by exact_mod_cast hL0
  have hM0' : (0 : ℤ) < M := by exact_mod_cast hM
  have hLM : (0 : ℤ) < L * M := mul_pos hL0' hM0'
  -- it is enough to keep the position of `L x` among the values of the forms with coefficients `≤ L A`
  suffices H : ∃ y : ℤ, |y| ≤ L * A * ∑ i, |w i| + (L * C + 1) + L * M ∧ (M : ℤ) ∣ x - y ∧ ∀ (a : Fin d → ℤ) (c : ℤ), (∀ i, |a i| ≤ L * A) → |c| ≤ L * C + 1 →
      (lin a c v < L * x ↔ lin a c w < L * y) by
    obtain ⟨y, hyb, hy, hG⟩ := H
    refine ⟨y, ⟨fun a c ha hc => ?_, fun i => ?_⟩, hL ▸ hyb⟩
    · rw [lin_snoc, lin_snoc]
      obtain ⟨b, hb⟩ : ∃ b, a (Fin.last d) = b := ⟨_, rfl⟩
      have hbA := ha (Fin.last d)
      rw [hb] at hbA ⊢
      have ha' : ∀ i : Fin d, |a i.castSucc| ≤ A := fun i => ha _
      rcases lt_trichotomy b 0 with hb0 | rfl | hb0
      · -- `0 < g + b x` with `b < 0`: `L x < (L / |b|) g`
        rw [abs_of_neg hb0] at hbA
        obtain ⟨q, hq⟩ := hdiv b.natAbs (by omega) (by omega)
        have hq' : (L : ℤ) = -b * q := by rw [hq]; push_cast; rw [abs_of_neg hb0]
        have q0 : (0 : ℤ) < q := by
          by_contra hh
          have : (q : ℤ) = 0 := by omega
          rw [this] at hq'; omega
        have qL : (q : ℤ) ≤ L := by nlinarith
        have k := hG (fun i => q * a i.castSucc) (q * c + -1) (fun i => by
            rw [abs_mul, abs_of_pos q0]; exact mul_le_mul qL (ha' i) (abs_nonneg _) hL0'.le) (by
            refine (abs_add_le _ _).trans (add_le_add ?_ (by norm_num))
            rw [abs_mul, abs_of_pos q0]; exact mul_le_mul qL hc (abs_nonneg _) hL0'.le)
        rw [lin_const, lin_const, lin_smul, lin_smul, hq'] at k
        constructor
        · intro hp
          by_contra hh
          have := k.2 (by nlinarith)
          nlinarith
        · intro hp
          by_contra hh
          have := k.1 (by nlinarith)
          nlinarith
      · simp only [zero_mul, add_zero]
        refine h.pos _ _ (fun i => (ha' i).trans ?_) (hc.trans ?_)
        · push_cast; nlinarith [Int.natCast_nonneg A]
        · push_cast; nlinarith [Int.natCast_nonneg C]
      · rw [abs_of_pos hb0] at hbA
        obtain ⟨q, hq⟩ := hdiv b.natAbs (by omega) (by omega)
        have hq' : (L : ℤ) = b * q := by rw [hq]; push_cast; rw [abs_of_pos hb0]
        have q0 : (0 : ℤ) < q := by
          by_contra hh
          have : (q : ℤ) = 0 := by omega
          rw [this] at hq'; omega
        have qL : (q : ℤ) ≤ L := by nlinarith
        have k := hG (fun i => -q * a i.castSucc) (-q * c) (fun i => by
            rw [abs_mul, abs_neg, abs_of_pos q0]; exact mul_le_mul qL (ha' i) (abs_nonneg _) hL0'.le) (by
            rw [abs_mul, abs_neg, abs_of_pos q0]; exact (mul_le_mul qL hc (abs_nonneg _) hL0'.le).trans (by omega))
        rw [lin_smul, lin_smul, hq'] at k
        constructor
        · intro hp
          have := k.1 (by nlinarith)
          by_contra hh; nlinarith
        · intro hp
          have := k.2 (by nlinarith)
          by_contra hh; nlinarith
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using hy
      · simpa using (Dvd.intro_left (L : ℤ) (by push_cast; rfl)).trans (h.mod i)
  have hmod := h.mod
  obtain ⟨B, hB⟩ : ∃ B : ℤ, (L * A : ℤ) * ∑ i, |w i| + (L * C + 1) = B := ⟨_, rfl⟩
  have B0 : 0 ≤ B := by rw [← hB]; positivity
  have low : ∀ (a : Fin d → ℤ) (c : ℤ), (∀ i, |a i| ≤ L * A) → |c| ≤ L * C + 1 → |lin a c w| ≤ B := fun a c ha hc =>
    hB ▸ abs_lin_le ha hc w
  rw [hB]
  by_cases hex : ∃ g : ℤ, ∃ (a : Fin d → ℤ) (c : ℤ), (∀ i, |a i| ≤ L * A) ∧ |c| ≤ L * C + 1 ∧ g = lin a c v ∧ g < L * x
  · obtain ⟨g, ⟨a₀, c₀, ha₀, hc₀, rfl, hg⟩, hmax⟩ := Int.exists_greatest_of_bdd
      (P := fun g => ∃ (a : Fin d → ℤ) (c : ℤ), (∀ i, |a i| ≤ L * A) ∧ |c| ≤ L * C + 1 ∧ g = lin a c v ∧ g < L * x)
      ⟨L * x, fun z hz => by obtain ⟨_, _, _, _, _, hz⟩ := hz; exact hz.le⟩ hex
    obtain ⟨δ, hδ⟩ : ∃ δ, (L : ℤ) * x - lin a₀ c₀ v = δ := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r, (δ - 1) % (L * M : ℤ) + 1 = r := ⟨_, rfl⟩
    have r1 : 1 ≤ r := by have := Int.emod_nonneg (δ - 1) hLM.ne'; omega
    have r2 : r ≤ L * M := by have := Int.emod_lt_of_pos (δ - 1) hLM; omega
    have r3 : r ≤ δ := by
      have := Int.emod_add_mul_ediv (δ - 1) (L * M : ℤ)
      have := mul_nonneg hLM.le (Int.ediv_nonneg (show 0 ≤ δ - 1 by omega) hLM.le); omega
    have r4 : δ ≤ L * M → r = δ := fun hh => by
      rw [Int.emod_eq_of_lt (by omega) (by omega)] at hr; omega
    obtain ⟨j, hj⟩ : (L * M : ℤ) ∣ δ - r :=
      ⟨(δ - 1) / (L * M), by have := Int.emod_add_mul_ediv (δ - 1) (L * M : ℤ); linarith⟩
    obtain ⟨j', hj'⟩ : (L * M : ℤ) ∣ lin a₀ c₀ v - lin a₀ c₀ w := by
      have := lin_mod hmod a₀ c₀; push_cast at this; exact this
    have hy : (L : ℤ) * (x - M * (j + j')) = lin a₀ c₀ w + r := by linear_combination hδ + hj + hj'
    refine ⟨x - M * (j + j'), ?_, ⟨j + j', by ring⟩, fun a c ha hc => ?_⟩
    · have b := abs_le.1 (low a₀ c₀ ha₀ hc₀)
      have hL1 : (1 : ℤ) ≤ L := hL0'
      have h1 : |x - M * (j + j')| ≤ L * |x - M * (j + j')| := le_mul_of_one_le_left (abs_nonneg _) hL1
      have h2 : |(L : ℤ) * (x - M * (j + j'))| = L * |x - M * (j + j')| := by rw [abs_mul, abs_of_pos hL0']
      rw [← h2, hy] at h1
      exact h1.trans (abs_le.2 ⟨by linarith, by linarith⟩)
    rw [hy]
    -- compare the form `(a, c)` with the greatest one
    have cmp : ∀ e : ℤ, |e| ≤ L * M → (0 < lin a c v - lin a₀ c₀ v + e ↔ 0 < lin a c w - lin a₀ c₀ w + e) := by
      intro e he
      have := h.pos (fun i => a i - a₀ i) (c - c₀ + e) (fun i => by
          refine (abs_sub _ _).trans ?_
          have := ha i; have := ha₀ i; push_cast; linarith) (by
          refine (abs_add_le _ _).trans ?_
          have := abs_sub c c₀; push_cast; linarith)
      rwa [lin_const, lin_const, lin_sub, lin_sub] at this
    have h0 := cmp 0 (by rw [abs_zero]; exact hLM.le)
    have h1 := cmp (-r) (by rw [abs_neg, abs_of_pos (by omega)]; exact r2)
    have h1' := cmp (-r + 1) (by rw [abs_of_nonpos (by omega)]; omega)
    constructor
    · intro hlt
      have := hmax _ ⟨a, c, ha, hc, rfl, hlt⟩
      by_contra hh
      have := h0.2 (by omega)
      omega
    · intro hlt
      by_contra hh
      have := h1'.1 (by omega)
      omega
  · push Not at hex
    -- all forms are at least `L x`: go far to the left
    obtain ⟨e, he⟩ : ∃ e, (-B - x) % (M : ℤ) = e := ⟨_, rfl⟩
    have e0 : 0 ≤ e := he ▸ Int.emod_nonneg _ hM0'.ne'
    have e1 : e < M := he ▸ Int.emod_lt_of_pos _ hM0'
    have hML : (M : ℤ) ≤ L * M := le_mul_of_one_le_left hM0'.le hL0'
    refine ⟨-B - e, abs_le.2 ⟨by linarith, by linarith⟩, ?_, fun a c ha hc => ⟨fun hlt => ?_, fun hlt => ?_⟩⟩
    · have := Int.emod_add_mul_ediv (-B - x) (M : ℤ)
      exact ⟨-((-B - x) / M), by rw [he] at this; linear_combination this⟩
    · exact absurd hlt (not_lt.2 (hex _ a c ha hc rfl))
    · exfalso
      have l := (abs_le.1 (low a c ha hc)).1
      have k3 : (L : ℤ) * (-B - e) ≤ -B := by nlinarith
      linarith

/-- One more coordinate. -/
theorem back (hA : 1 ≤ A) (hM : 1 ≤ M)
    (h : Eqv (2 * (A.factorial * A)) (2 * (A.factorial * C + 1) + A.factorial * M) (A.factorial * M) v w) (x : ℤ) :
    ∃ y, Eqv A C M (Fin.snoc v x : Fin (d + 1) → ℤ) (Fin.snoc w y) :=
  (back_bdd hA hM h x).imp fun _ h => h.1

/-- The parameters needed for one more coordinate. -/
def up (q : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (2 * (q.1.factorial * q.1), 2 * (q.1.factorial * q.2.1 + 1) + q.1.factorial * q.2.2, q.1.factorial * q.2.2)

/-- `Eqv` with bundled parameters. -/
def E {d : ℕ} (q : ℕ × ℕ × ℕ) (v w : Fin d → ℤ) : Prop := Eqv q.1 q.2.1 q.2.2 v w

lemma up_pos {q : ℕ × ℕ × ℕ} (h : 1 ≤ q.1 ∧ 1 ≤ q.2.2) : 1 ≤ (up q).1 ∧ 1 ≤ (up q).2.2 := by
  have := q.1.factorial_pos
  exact ⟨by unfold up; have := Nat.mul_pos this h.1; dsimp only; omega, Nat.mul_pos this h.2⟩

lemma le_up {q : ℕ × ℕ × ℕ} : q.1 ≤ (up q).1 ∧ q.2.1 ≤ (up q).2.1 ∧ q.2.2 ∣ (up q).2.2 := by
  have := q.1.factorial_pos
  refine ⟨?_, ?_, Dvd.intro_left _ rfl⟩ <;> unfold up <;> dsimp only <;> nlinarith

lemma up_iter_pos {q : ℕ × ℕ × ℕ} (h : 1 ≤ q.1 ∧ 1 ≤ q.2.2) (m : ℕ) : 1 ≤ (up^[m] q).1 ∧ 1 ≤ (up^[m] q).2.2 := by
  induction m with
  | zero => exact h
  | succ m ih => rw [Function.iterate_succ_apply']; exact up_pos ih

lemma le_up_iter {q : ℕ × ℕ × ℕ} (m : ℕ) :
    q.1 ≤ (up^[m] q).1 ∧ q.2.1 ≤ (up^[m] q).2.1 ∧ q.2.2 ∣ (up^[m] q).2.2 := by
  induction m with
  | zero => exact ⟨le_rfl, le_rfl, dvd_rfl⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have := le_up (q := up^[m] q)
    exact ⟨ih.1.trans this.1, ih.2.1.trans this.2.1, ih.2.2.trans this.2.2⟩

/-- Several more coordinates. -/
theorem back_iter {q : ℕ × ℕ × ℕ} (hq : 1 ≤ q.1 ∧ 1 ≤ q.2.2) {d : ℕ} (m : ℕ) {v w : Fin d → ℤ}
    (h : E (up^[m] q) v w) (x : Fin m → ℤ) :
    ∃ y : Fin m → ℤ, E q (Fin.append v x) (Fin.append w y) := by
  induction m generalizing q with
  | zero =>
    refine ⟨x, ?_⟩
    have e : ∀ u : Fin d → ℤ, Fin.append u x = u := by
      intro u
      have : x = Fin.elim0 := Subsingleton.elim _ _
      rw [this]; funext i; exact Fin.append_left u _ i
    rw [e, e]; exact h
  | succ m ih =>
    rw [Function.iterate_succ_apply] at h
    obtain ⟨y, hy⟩ := ih (up_pos hq) h (Fin.init x)
    obtain ⟨z, hz⟩ := back hq.1 hq.2 hy (x (Fin.last m))
    refine ⟨Fin.snoc y z, ?_⟩
    have e1 := Fin.append_snoc v (Fin.init x) (x (Fin.last m))
    have e2 := Fin.append_snoc w y z
    rw [Fin.snoc_init_self] at e1
    rw [e1, e2]
    exact hz

end Back
end IsoStrip
