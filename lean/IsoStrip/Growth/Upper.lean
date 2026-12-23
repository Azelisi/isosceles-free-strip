import IsoStrip.Periodic.Families
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The upper bound for the excess, conditional on a strong form of Roth's theorem

Kelley and Meka, and Bloom and Sisask, proved `r₃(N) ≤ N exp(-c (log N)^(1/9))` for large `N`. This is not in Mathlib, so it is
a hypothesis here. It implies `T(n,k) ≤ n + exp(C (log k)^9)`.
-/

open Finset

namespace IsoStrip
namespace Upper

open Periodic Real

/-- The Kelley–Meka bound in the form of Bloom and Sisask. -/
def StrongRoth : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (rothNumberNat N : ℝ) ≤ N * exp (-(c * log N ^ (1 / 9 : ℝ)))

lemma card_le_roth {N : ℕ} [NeZero N] {B : Finset (ZMod N)} (hB : ThreeAPFree (B : Set (ZMod N))) : #B ≤ rothNumberNat N := by
  classical
  rw [← card_image_of_injective B (ZMod.val_injective N)]
  refine ThreeAPFree.le_rothNumberNat _ ?_ (fun x hx => ?_) rfl
  · intro a ha b hb c hc h
    simp only [coe_image, Set.mem_image, mem_coe] at ha hb hc
    obtain ⟨a, ha, rfl⟩ := ha
    obtain ⟨b, hb, rfl⟩ := hb
    obtain ⟨c, hc, rfl⟩ := hc
    have h' := congrArg (fun m : ℕ => (m : ZMod N)) h
    simp only [Nat.cast_add, ZMod.natCast_zmod_val] at h'
    rw [hB (mem_coe.2 ha) (mem_coe.2 hb) (mem_coe.2 hc) h']
  · obtain ⟨a, _, rfl⟩ := mem_image.1 hx
    exact ZMod.val_lt a

lemma doubling_of_roth {c : ℝ} (hc : 0 < c) {N₀ : ℕ}
    (h : ∀ N : ℕ, N₀ ≤ N → (rothNumberNat N : ℝ) ≤ N * exp (-(c * log N ^ (1 / 9 : ℝ)))) (K : ℕ) :
    Doubling K (N₀ + ⌊exp ((log (8 * K ^ 4) / c) ^ 9)⌋₊ + 1) := by
  intro Z hZ hC
  by_contra hcon
  push Not at hcon
  obtain ⟨hK, N, hN, B, hB, h1⟩ := dense_model hZ (by omega) hcon
  have : NeZero N := ⟨by omega⟩
  have N1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have K1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hK4 : (1 : ℝ) ≤ 8 * K ^ 4 := by have := one_le_pow₀ (n := 4) K1; linarith
  have b1 : (#B : ℝ) ≤ N * exp (-(c * log N ^ (1 / 9 : ℝ))) :=
    le_trans (by exact_mod_cast card_le_roth hB) (h N (by omega))
  have b2 : (N : ℝ) ≤ 8 * K ^ 4 * #B := by exact_mod_cast h1
  have b3 : exp (c * log N ^ (1 / 9 : ℝ)) ≤ 8 * K ^ 4 := by
    have : (N : ℝ) ≤ 8 * K ^ 4 * (N * exp (-(c * log N ^ (1 / 9 : ℝ)))) := b2.trans (mul_le_mul_of_nonneg_left b1 (by linarith))
    rw [exp_neg] at this
    have e := exp_pos (c * log N ^ (1 / 9 : ℝ))
    have h2 : (N : ℝ) * exp (c * log N ^ (1 / 9 : ℝ)) ≤ N * (8 * K ^ 4) := by
      calc (N : ℝ) * exp (c * log N ^ (1 / 9 : ℝ)) ≤ 8 * K ^ 4 * (N * (exp (c * log N ^ (1 / 9 : ℝ)))⁻¹) * exp (c * log N ^ (1 / 9 : ℝ)) :=
            mul_le_mul_of_nonneg_right this e.le
        _ = N * (8 * K ^ 4) := by field_simp
    exact le_of_mul_le_mul_left h2 (by linarith)
  have b4 : log N ^ (1 / 9 : ℝ) ≤ log (8 * K ^ 4) / c := by
    rw [le_div_iff₀ hc, mul_comm]
    exact (le_log_iff_exp_le (by linarith)).2 b3
  have l0 : 0 ≤ log N := log_nonneg N1
  have b5 : log N ≤ (log (8 * K ^ 4) / c) ^ 9 := by
    calc log N = (log N ^ (1 / 9 : ℝ)) ^ 9 := by
          rw [← rpow_natCast, ← rpow_mul l0]; norm_num
      _ ≤ _ := pow_le_pow_left₀ (rpow_nonneg l0 _) b4 9
  have b6 : (N : ℝ) ≤ exp ((log (8 * K ^ 4) / c) ^ 9) := (log_le_iff_le_exp (by linarith)).1 b5
  have := Nat.le_floor b6
  omega

/-- **Upper bound for the excess**, assuming the strong form of Roth's theorem. -/
theorem upper (h : StrongRoth) : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 2 ≤ k → ∀ n : ℕ, (T Iso n k : ℝ) ≤ n + exp (C * log k ^ 9) := by
  obtain ⟨c, hc, N₀, h⟩ := h
  refine ⟨(18 / c) ^ 9 + 80 + 30 * (N₀ + 2), by positivity, fun k hk n => ?_⟩
  obtain ⟨K, hK⟩ : ∃ K, 2 * (k * k) + 1 = K := ⟨_, rfl⟩
  have hd : Doubling (2 * (k * k) + 1) (N₀ + ⌊exp ((log (8 * (K : ℝ) ^ 4) / c) ^ 9)⌋₊ + 1) := by
    rw [hK]; exact doubling_of_roth hc h K
  have hT := (T_le hd (rect_alpha 1 k) (rect_row 1 (by omega)) n).2
  rw [← T_iso] at hT
  obtain ⟨X, hX⟩ : ∃ X, (log (8 * (K : ℝ) ^ 4) / c) ^ 9 = X := ⟨_, rfl⟩
  rw [hX] at hT
  obtain ⟨l, hl⟩ : ∃ l, log (k : ℝ) = l := ⟨_, rfl⟩
  have k2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have k0 : (0 : ℝ) < k := by linarith
  have l1 : (0.69 : ℝ) ≤ l := by
    have := log_two_gt_d9
    have h2 := log_le_log (by norm_num) k2
    rw [hl] at h2; linarith
  have l8 : (0.05 : ℝ) ≤ l ^ 8 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) l1 8)
  have l9 : l * 0.05 ≤ l ^ 9 := by
    calc l * 0.05 ≤ l * l ^ 8 := mul_le_mul_of_nonneg_left l8 (by linarith)
      _ = l ^ 9 := by ring
  -- the logarithm of `8 K^4`
  have hK3 : (K : ℝ) ≤ 3 * k ^ 2 := by rw [← hK]; push_cast; nlinarith
  have K1 : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  have logK : log (8 * (K : ℝ) ^ 4) ≤ 18 * l := by
    have : 8 * (K : ℝ) ^ 4 ≤ (k : ℝ) ^ 18 := by
      calc 8 * (K : ℝ) ^ 4 ≤ 8 * (3 * (k : ℝ) ^ 2) ^ 4 := by
            have := pow_le_pow_left₀ (by linarith) hK3 4; linarith
        _ = 648 * (k : ℝ) ^ 8 := by ring
        _ ≤ (k : ℝ) ^ 10 * (k : ℝ) ^ 8 := by
            have : (2 : ℝ) ^ 10 ≤ (k : ℝ) ^ 10 := pow_le_pow_left₀ (by norm_num) k2 10
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (k : ℝ) ^ 18 := by ring
    have h2 := log_le_log (by positivity) this
    rw [log_pow, hl] at h2; exact_mod_cast h2
  have X1 : X ≤ (18 / c) ^ 9 * l ^ 9 := by
    rw [← hX, ← mul_pow]
    refine pow_le_pow_left₀ (div_nonneg (log_nonneg ?_) hc.le) ?_ 9
    · have := one_le_pow₀ (n := 4) K1; linarith
    · rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right logK hc.le
  have X0 : 0 ≤ X := by
    rw [← hX]
    exact pow_nonneg (div_nonneg (log_nonneg (by have := one_le_pow₀ (n := 4) K1; linarith)) hc.le) 9
  have eX : 1 ≤ exp X := one_le_exp X0
  have C1 : ((N₀ + ⌊exp X⌋₊ + 1 : ℕ) : ℝ) ≤ (N₀ + 2) * exp X := by
    push_cast
    have := Nat.floor_le (exp_pos X).le
    nlinarith [Nat.cast_nonneg (α := ℝ) N₀]
  have C2 : ((N₀ : ℝ) + 2) ≤ exp (30 * (N₀ + 2) * l ^ 9) := by
    have h1 : (N₀ : ℝ) + 2 ≤ exp (N₀ + 2) := by have := add_one_le_exp ((N₀ : ℝ) + 2); linarith
    refine h1.trans (exp_le_exp.2 ?_)
    have : (1 : ℝ) ≤ 30 * l ^ 9 := by nlinarith
    nlinarith [Nat.cast_nonneg (α := ℝ) N₀]
  have C3 : 2 * ((k : ℝ) * k) ≤ exp (80 * l ^ 9) := by
    have e : (k : ℝ) = exp l := by rw [← hl, exp_log k0]
    calc 2 * ((k : ℝ) * k) ≤ k ^ 3 := by nlinarith
      _ = exp (3 * l) := by rw [e, ← exp_natCast_mul]; norm_num
      _ ≤ _ := exp_le_exp.2 (by linarith)
  have fin : (2 * (k * k) * (N₀ + ⌊exp X⌋₊ + 1 : ℕ) : ℝ) ≤ exp (((18 / c) ^ 9 + 80 + 30 * (N₀ + 2)) * l ^ 9) := by
    calc (2 * (k * k) * (N₀ + ⌊exp X⌋₊ + 1 : ℕ) : ℝ) ≤ exp (80 * l ^ 9) * (exp (30 * (N₀ + 2) * l ^ 9) * exp ((18 / c) ^ 9 * l ^ 9)) := by
          refine mul_le_mul C3 (C1.trans ?_) (by positivity) (exp_pos _).le
          exact mul_le_mul C2 (exp_le_exp.2 X1) (exp_pos _).le (exp_pos _).le
      _ = _ := by rw [← exp_add, ← exp_add]; ring_nf
  have hT' : (T Iso n k : ℝ) ≤ n + 2 * (k * k) * (N₀ + ⌊exp X⌋₊ + 1 : ℕ) := by exact_mod_cast hT
  rw [hl]
  linarith

end Upper
end IsoStrip
