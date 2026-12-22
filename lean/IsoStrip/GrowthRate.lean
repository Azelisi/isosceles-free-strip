import IsoStrip.Growth
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# `E(k) ≥ c k / log k`

The primes for `Growth.growth` are found with Chebyshev's bounds and the pigeonhole principle: a positive
proportion of the primes up to `N` lies in one of 12 intervals `(y, 6y/5]`.
-/

namespace IsoStrip
namespace Growth

open Real Filter

/-- Every second element of a set of odd primes in a short interval. -/
lemma primes_of_finset {T : Finset ℕ} {f : ℕ} (hf : 1 ≤ f) (hT : 2 * f ≤ T.card) (hp : ∀ q ∈ T, q.Prime)
    {y : ℝ} (hy : 16 * (f : ℝ) ≤ y) (hy0 : 10 ≤ y) (h1 : ∀ q ∈ T, y < q) (h2 : ∀ q ∈ T, (q : ℝ) ≤ 6 / 5 * y) :
    ∃ p : ℕ → ℤ, Primes f p ∧ ∃ q ∈ T, p f = q := by
  let e : ℕ → ℕ := fun j => if h : j < T.card then T.orderEmbOfFin rfl ⟨j, h⟩ else 0
  have em : ∀ j < T.card, e j ∈ T := fun j hj => by
    simp only [e, dite_eq_left hj]; exact Finset.orderEmbOfFin_mem _ _ _
  have es : ∀ j, j + 1 < T.card → e j < e (j + 1) := fun j hj => by
    simp only [e, dite_eq_left hj, dite_eq_left (show j < T.card by omega)]
    exact (T.orderEmbOfFin rfl).strictMono (by simp [Fin.lt_def])
  have eo : ∀ j < T.card, e j % 2 = 1 := fun j hj => by
    have a := h1 _ (em j hj)
    have : (2 : ℝ) < e j := by linarith
    have : 2 < e j := by exact_mod_cast this
    rcases (hp _ (em j hj)).eq_two_or_odd with h | h <;> omega
  refine ⟨fun i => (e (2 * (i - 1)) : ℤ), ⟨hf, ?_, ?_, ?_, ?_, ?_⟩, _, em (2 * (f - 1)) (by omega), rfl⟩
  · intro i a b; exact ⟨_, hp _ (em _ (by omega)), rfl⟩
  · intro i a b; have := eo (2 * (i - 1)) (by omega); omega
  · intro i a b
    have a1 := es (2 * (i - 1)) (by omega)
    have a2 := es (2 * (i - 1) + 1) (by omega)
    have b1 := eo (2 * (i - 1)) (by omega)
    have b2 := eo (2 * (i - 1) + 1) (by omega)
    have b3 := eo (2 * (i - 1) + 1 + 1) (by omega)
    have : 2 * (i + 1 - 1) = 2 * (i - 1) + 1 + 1 := by omega
    show (e (2 * (i - 1)) : ℤ) + 4 ≤ (e (2 * (i + 1 - 1)) : ℤ)
    rw [this]; omega
  · have a := h1 _ (em (2 * (1 - 1)) (by omega))
    have : (16 * (f : ℝ)) ≤ (e (2 * (1 - 1)) : ℝ) := by linarith
    exact_mod_cast this
  · have a := h1 _ (em (2 * (1 - 1)) (by omega))
    have b := h2 _ (em (2 * (f - 1)) (by omega))
    have hf0 : (0 : ℝ) ≤ f := by positivity
    have : 2 * (e (2 * (f - 1)) : ℝ) ^ 2 < 3 * ((e (2 * (1 - 1)) : ℝ) ^ 2 - 4 * (f : ℝ) ^ 2 - 1) := by
      have b' : (e (2 * (f - 1)) : ℝ) ^ 2 ≤ (6 / 5 * y) ^ 2 := pow_le_pow_left₀ (by positivity) b 2
      have a' : y ^ 2 ≤ (e (2 * (1 - 1)) : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) a.le 2
      have f' : (16 * (f : ℝ)) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by positivity) hy 2
      nlinarith
    exact_mod_cast this

/-- One of 12 intervals of ratio `6/5` contains many primes. -/
lemma many_primes {N : ℕ} (hN : 1000 ≤ N) (hl : log N ≤ 1 / 1000 * √N) :
    ∃ y : ℝ, (N : ℝ) / 9 ≤ y ∧ ∃ T : Finset ℕ, (∀ q ∈ T, q.Prime ∧ q ≤ N ∧ y < q ∧ (q : ℝ) ≤ 6 / 5 * y) ∧
      (N : ℝ) / (48 * log N) ≤ T.card := by
  classical
  have hN' : (1000 : ℝ) ≤ N := by exact_mod_cast hN
  have hs0 : 0 ≤ √(N : ℝ) := sqrt_nonneg _
  have hs : √(N : ℝ) * √N = N := mul_self_sqrt (by linarith)
  have hs1 : √(N : ℝ) ≤ N := by nlinarith [show (1 : ℝ) ≤ √N from one_le_sqrt.2 (by linarith)]
  have hlog : 0 < log N := log_pos (by linarith)
  have l2 := log_two_gt_d9
  have l2' := log_two_lt_d9
  let I : ℕ → Finset ℕ := fun s => (Nat.primesLE N).filter fun q => (N : ℝ) * (5 / 6) ^ (s + 1) < q ∧ (q : ℝ) ≤ N * (5 / 6) ^ s
  let A : Finset ℕ := (Nat.primesLE N).filter fun q => (N : ℝ) * (5 / 6) ^ 12 < q
  have hA : A ⊆ (Finset.range 12).biUnion I := by
    intro q hq
    simp only [A, Finset.mem_filter] at hq
    by_contra hh
    simp only [I, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, not_exists, not_and] at hh
    have : ∀ s ≤ 12, (q : ℝ) ≤ N * (5 / 6) ^ s := by
      intro s
      induction s with
      | zero => intro _; simpa using (Nat.mem_primesLE.1 hq.1).1
      | succ s ih =>
        intro hs
        by_contra hc
        exact hh s (by omega) hq.1 (not_le.1 hc) (ih (by omega))
    linarith [this 12 le_rfl, hq.2]
  -- the primes in `A` carry a positive proportion of `θ N`
  have th : (N : ℝ) / 4 ≤ A.card * log N := by
    have t1 := Chebyshev.theta_ge N
    have t2 := Chebyshev.theta_le_log4_mul_x (x := (N : ℝ) * (5 / 6) ^ 12) (by positivity)
    have t3 : Chebyshev.theta N ≤ Chebyshev.theta ((N : ℝ) * (5 / 6) ^ 12) + A.card * log N := by
      rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE,
        ← Finset.sum_filter_add_sum_filter_not (Nat.primesLE N) (fun q : ℕ => (N : ℝ) * (5 / 6) ^ 12 < q)]
      have u1 : ∑ q ∈ (Nat.primesLE N).filter (fun q : ℕ => ¬ (N : ℝ) * (5 / 6) ^ 12 < q), log (q : ℝ) ≤
          ∑ q ∈ Nat.primesLE ⌊(N : ℝ) * (5 / 6) ^ 12⌋₊, log (q : ℝ) := by
        have sub : (Nat.primesLE N).filter (fun q : ℕ => ¬ (N : ℝ) * (5 / 6) ^ 12 < q) ⊆
            Nat.primesLE ⌊(N : ℝ) * (5 / 6) ^ 12⌋₊ := by
          intro q hq
          simp only [Finset.mem_filter, not_lt] at hq
          exact Nat.mem_primesLE.2 ⟨Nat.le_floor hq.2, (Nat.mem_primesLE.1 hq.1).2⟩
        have nn : ∀ q ∈ Nat.primesLE ⌊(N : ℝ) * (5 / 6) ^ 12⌋₊,
            q ∉ (Nat.primesLE N).filter (fun q : ℕ => ¬ (N : ℝ) * (5 / 6) ^ 12 < q) → 0 ≤ log (q : ℝ) := by
          intro q hq _
          have : 1 ≤ q := (Nat.mem_primesLE.1 hq).2.one_lt.le
          exact log_nonneg (by exact_mod_cast this)
        exact Finset.sum_le_sum_of_subset_of_nonneg sub nn
      have u2 : ∑ q ∈ (Nat.primesLE N).filter (fun q : ℕ => (N : ℝ) * (5 / 6) ^ 12 < q), log (q : ℝ) ≤ A.card * log N := by
        have u3 : ∀ q ∈ A, log (q : ℝ) ≤ log N := by
          intro q hq
          have hq' := Nat.mem_primesLE.1 (Finset.mem_filter.1 hq).1
          exact log_le_log (by exact_mod_cast hq'.2.pos) (by exact_mod_cast hq'.1)
        have u4 := Finset.sum_le_card_nsmul A (fun q : ℕ => log (q : ℝ)) (log N) u3
        rw [nsmul_eq_mul] at u4
        exact u4
      linarith
    have l4 : log 4 = 2 * log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
    have l1 : log ((N : ℝ) + 1) ≤ log 2 + log N := by
      rw [← log_mul (by norm_num) (by linarith)]
      exact log_le_log (by linarith) (by linarith)
    have e1 : √(N : ℝ) * log N ≤ 1 / 1000 * N := by nlinarith
    rw [l4] at t2
    have e2 : 2 * log 2 * ((N : ℝ) * (5 / 6) ^ 12) ≤ 0.16 * N := by
      have : 2 * log 2 * (5 / 6 : ℝ) ^ 12 ≤ 0.16 := by norm_num at l2' ⊢; linarith
      nlinarith
    have e3 : 0.69 * (N : ℝ) ≤ N * log 2 := by nlinarith
    linarith
  obtain ⟨s, hs12, hsc⟩ : ∃ s < 12, (N : ℝ) / (48 * log N) ≤ (I s).card := by
    by_contra hh
    push Not at hh
    have c1 : (A.card : ℝ) ≤ ∑ s ∈ Finset.range 12, ((I s).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hA).trans Finset.card_biUnion_le
    have c2 : ∑ s ∈ Finset.range 12, ((I s).card : ℝ) < ∑ _s ∈ Finset.range 12, (N : ℝ) / (48 * log N) :=
      Finset.sum_lt_sum_of_nonempty ⟨0, by simp⟩ fun s hs => hh s (Finset.mem_range.1 hs)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at c2
    have c3 : ((12 : ℕ) : ℝ) * ((N : ℝ) / (48 * log N)) * log N = N / 4 := by field_simp; norm_num
    have := mul_lt_mul_of_pos_right (c1.trans_lt c2) hlog
    linarith
  refine ⟨N * (5 / 6) ^ (s + 1), ?_, I s, fun q hq => ?_, hsc⟩
  · have : (5 / 6 : ℝ) ^ 12 ≤ (5 / 6) ^ (s + 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h9 : (1 / 9 : ℝ) ≤ (5 / 6) ^ 12 := by norm_num
    nlinarith
  · simp only [I, Finset.mem_filter] at hq
    obtain ⟨a, b, c⟩ := hq
    refine ⟨(Nat.mem_primesLE.1 a).2, (Nat.mem_primesLE.1 a).1, b, c.trans (le_of_eq ?_)⟩
    rw [pow_succ]; ring

/-- `T(n,k) ≥ n + c k / log k` for all large `k` and all `n ≥ 1`. -/
theorem growth_rate : ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ n : ℕ, 1 ≤ n →
    ∃ S : Finset Pt, (∀ P ∈ S, InStrip (n : ℤ) (k : ℤ) P) ∧ IsoFree (S : Set Pt) ∧
      (n : ℝ) + c * (k / log k) ≤ S.card := by
  have ev : ∀ᶠ x : ℝ in atTop, log x ≤ 1 / 1000 * √x := by
    have := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).bound (show (0 : ℝ) < 1 / 1000 by norm_num)
    filter_upwards [this, eventually_ge_atTop 1] with x hx h1
    rw [← sqrt_eq_rpow, norm_of_nonneg (log_nonneg h1), norm_of_nonneg (sqrt_nonneg x)] at hx
    exact hx
  obtain ⟨X, hX⟩ := eventually_atTop.1 ev
  obtain ⟨K, hK1, hK2⟩ : ∃ K : ℕ, X + 1 ≤ K ∧ (1001 : ℝ) ≤ K := by
    obtain ⟨K, hK⟩ := exists_nat_ge (max (X + 1) 1001)
    exact ⟨K, (le_max_left _ _).trans hK, (le_max_right _ _).trans hK⟩
  refine ⟨1 / 1000, by norm_num, K, fun k hk n hn => ?_⟩
  have hk' : (K : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨N, rfl⟩ : ∃ N, k = N + 1 := ⟨k - 1, by
    have : (0 : ℝ) < k := by linarith
    have : 0 < k := by exact_mod_cast this
    omega⟩
  have hk2 : (K : ℝ) ≤ N + 1 := by exact_mod_cast hk
  have hN' : (1000 : ℝ) ≤ N := by linarith
  have hN : 1000 ≤ N := by exact_mod_cast hN'
  have hl := hX N (by linarith)
  have hs : √(N : ℝ) * √N = N := mul_self_sqrt (by linarith)
  have hs1 : √(N : ℝ) ≤ N := by nlinarith [show (1 : ℝ) ≤ √N from one_le_sqrt.2 (by linarith)]
  have hl1 : 1 ≤ log N := by
    rw [← log_exp 1]
    exact log_le_log (exp_pos 1) (by linarith [exp_one_lt_d9])
  have hl0 : 0 < log N := by linarith
  obtain ⟨y, hy, T, hT, hc⟩ := many_primes hN hl
  -- the number of steps
  obtain ⟨q, hq⟩ : ∃ q : ℝ, (N : ℝ) / (160 * log N) = q := ⟨_, rfl⟩
  have hqe : q * (160 * log N) = N := by rw [← hq]; field_simp
  have q6 : 6 ≤ q := by
    by_contra hh
    nlinarith
  have hqN : 160 * q ≤ N := by nlinarith
  have hf1 := Nat.floor_le (show 0 ≤ q by linarith)
  have hf2 := Nat.lt_floor_add_one q
  have h3 : (N : ℝ) / (48 * log N) = 160 / 48 * q := by rw [← hq]; field_simp
  rw [h3] at hc
  obtain ⟨p, hp, r, hrT, hpr⟩ := primes_of_finset (T := T) (f := ⌊q⌋₊) (Nat.le_floor (by norm_num; linarith))
    (by
      have : (2 * ⌊q⌋₊ : ℝ) ≤ T.card := by linarith
      exact_mod_cast this)
    (fun q hq => (hT q hq).1) (y := y) (by linarith) (by linarith) (fun q hq => (hT q hq).2.2.1) (fun q hq => (hT q hq).2.2.2)
  obtain ⟨S, s1, s2, s3⟩ := growth hp n hn
  refine ⟨S, fun P hP => ?_, s2, ?_⟩
  · have a := s1 P hP
    have b := (hT r hrT).2.1
    rw [hpr] at a
    simp only [InStrip] at a ⊢
    push_cast; omega
  · have s3' : (S.card : ℝ) + 1 = n + ⌊q⌋₊ := by exact_mod_cast s3
    have m : log N ≤ log ((N + 1 : ℕ) : ℝ) := log_le_log (by linarith) (by push_cast; linarith)
    have a : ((N + 1 : ℕ) : ℝ) / log ((N + 1 : ℕ) : ℝ) ≤ 2 * N / log N :=
      div_le_div₀ (by linarith) (by push_cast; linarith) hl0 m
    have b : 2 * (N : ℝ) / log N = 320 * q := by rw [← hq]; field_simp; norm_num
    rw [b] at a
    linarith

/-- The excess is unbounded: for every `m` there is a number of rows `k` with `T(n,k) ≥ n + m` for all `n ≥ 1`. -/
theorem excess_unbounded (m : ℕ) : ∃ k : ℕ, ∀ n : ℕ, 1 ≤ n →
    ∃ S : Finset Pt, (∀ P ∈ S, InStrip (n : ℤ) (k : ℤ) P) ∧ IsoFree (S : Set Pt) ∧ n + m ≤ S.card := by
  obtain ⟨c, hc, K, h⟩ := growth_rate
  have ev := isLittleO_log_id_atTop.bound (show (0 : ℝ) < c / (m + 1) by positivity)
  obtain ⟨X, hX⟩ := eventually_atTop.1 ev
  obtain ⟨k, hk⟩ := exists_nat_ge (max X (max K 3))
  have k1 : X ≤ k := (le_max_left _ _).trans hk
  have k2 : (K : ℝ) ≤ k := (le_max_left _ _).trans ((le_max_right _ _).trans hk)
  have k3 : (3 : ℝ) ≤ k := (le_max_right _ _).trans ((le_max_right _ _).trans hk)
  have hl : 0 < log k := log_pos (by linarith)
  have b := hX k k1
  rw [norm_of_nonneg hl.le, id, norm_of_nonneg (by linarith)] at b
  refine ⟨k, fun n hn => ?_⟩
  obtain ⟨S, s1, s2, s3⟩ := h k (by exact_mod_cast k2) n hn
  refine ⟨S, s1, s2, ?_⟩
  have : (m : ℝ) + 1 ≤ c * (k / log k) := by
    rw [← mul_div_assoc, le_div_iff₀ hl]
    calc ((m : ℝ) + 1) * log k ≤ (m + 1) * (c / (m + 1) * k) := by gcongr
      _ = c * k := by field_simp
  have : (n : ℝ) + m ≤ S.card := by linarith
  exact_mod_cast this

end Growth
end IsoStrip
