import IsoStrip.Five.Far
import IsoStrip.Five.Lower
import IsoStrip.Five.BaseAll
import IsoStrip.Five.FirstAll

/-! # Five rows: `T(n,5)` for every `n ≥ 1` -/

namespace IsoStrip
namespace Five

theorem bound (n : ℕ) : Bd n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 1 with h0 | h1
    · obtain rfl : n = 0 := by omega
      intro f _; exact Nat.zero_le _
    · rcases Nat.lt_or_ge n 52 with h | h
      · exact base_case (fun k hk => base_all k (by norm_num at hk; exact hk)) h1 (by omega) ih
      · exact far_case (fun k hk => first_all k (by norm_num at hk; exact hk)) h ih

/-- The value of `T(n,5)`. -/
def T5 (n : ℕ) : ℕ := n + ([0, 4, 3, 3, 3, 3, 3, 3, 4, 3, 4, 3, 3, 2, 3, 2, 2, 3, 2, 3, 2, 3].getD n 2)

lemma T5_g (n : ℕ) : T5 n = n + g n := by
  rcases Nat.lt_or_ge n 22 with h | h
  · have : ∀ n < 22, T5 n = n + g n := by decide +kernel
    exact this n h
  · rw [g_ge h]; unfold T5
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using h)]; rfl

theorem T5_eq (n : ℕ) (hn : 1 ≤ n) :
    (∃ S : Finset Pt, (∀ P ∈ S, InStrip (n : ℤ) 5 P) ∧ IsoFree (S : Set Pt) ∧ S.card = T5 n) ∧
    ∀ S : Finset Pt, (∀ P ∈ S, InStrip (n : ℤ) 5 P) → IsoFree (S : Set Pt) → S.card ≤ T5 n := by
  rw [T5_g]
  refine ⟨lower hn, fun S hs hf => ?_⟩
  rw [card_eq_cnt S hs]
  exact bound n _ (good_mask S hf)

/-- `T(n,5) = n + 2` for `n ≥ 22`. -/
theorem five_eq (n : ℕ) (hn : 22 ≤ n) :
    (∃ S : Finset Pt, (∀ P ∈ S, InStrip (n : ℤ) 5 P) ∧ IsoFree (S : Set Pt) ∧ S.card = n + 2) ∧
    ∀ S : Finset Pt, (∀ P ∈ S, InStrip (n : ℤ) 5 P) → IsoFree (S : Set Pt) → S.card ≤ n + 2 := by
  have := T5_eq n (by omega)
  rwa [T5_g, g_ge hn] at this

end Five
end IsoStrip
