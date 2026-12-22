import IsoStrip.Four.Search
import IsoStrip.Four.OddCert

/-!
# Four rows, odd `n`: `T(n,4) = n + 1` for odd `n ≥ 15`

Strong induction on `n`: no node of odd length `n ≥ 15` of the search has `n + 2` points.
-/

namespace IsoStrip
namespace Four

/-- `T(n,4) ≤ n + 1` for odd `n ≥ 15`. -/
theorem card_le_odd (n : ℕ) (h15 : 15 ≤ n) (hodd : n % 2 = 1) (S : Finset Pt)
    (hstrip : ∀ P ∈ S, InStrip (n : ℤ) 4 P) (hS : IsoFree (S : Set Pt)) : S.card ≤ n + 1 := by
  induction n using Nat.strong_induction_on generalizing S with
  | _ n ih =>
  have h2 := card_le n (by omega) S hstrip hS
  by_contra hcon
  have hsum : S.card = cnt S n := card_eq_sum S hstrip
  have H := hyp_of_card (by omega) hstrip hS (by omega) (fun m h1 h2 h3 => ih m h2 h1 h3)
  rw [hodd] at H
  rcases pass_of_card ⟨explore_root, shapes0_ok, shapes1_ok⟩ hS H (by omega) (by omega) with
    ⟨w, -, -, h⟩ | ⟨_, _, _, _, _, -, -, h⟩
  · simp [noW] at h
  · simp [noSh] at h

/-- `T(n,4) = n + 1` for odd `n ≥ 15`. -/
theorem odd_eq (n : ℕ) (hn : 15 ≤ n) (hodd : n % 2 = 1) :
    (∃ S : Finset Pt, (∀ P ∈ S, InStrip (n : ℤ) 4 P) ∧ IsoFree (S : Set Pt) ∧ S.card = n + 1) ∧
    ∀ S : Finset Pt, (∀ P ∈ S, InStrip (n : ℤ) 4 P) → IsoFree (S : Set Pt) → S.card ≤ n + 1 := by
  obtain ⟨⟨S, hs, hf, hc⟩, -⟩ := Three.wu_odd n (by omega) hodd
  refine ⟨⟨S, fun P hP => ?_, hf, hc⟩, fun S hs hf => card_le_odd n hn hodd S hs hf⟩
  have := hs P hP
  simp only [InStrip] at this ⊢
  omega

end Four
end IsoStrip
