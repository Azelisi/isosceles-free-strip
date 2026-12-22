import IsoStrip.Four.Odd

/-! # Four rows: `T(n,4)` for every `n ≥ 1` -/

namespace IsoStrip
namespace Four

set_option maxRecDepth 100000 in
theorem explore11 : explore 1 11 noW (fun _ _ _ _ => true) 11 0 [] 0 0 0 = true := by decide +kernel

theorem card_le_eleven (S : Finset Pt) (hstrip : ∀ P ∈ S, InStrip ((11 : ℕ) : ℤ) 4 P)
    (hS : IsoFree (S : Set Pt)) : S.card ≤ 12 := by
  have h2 := card_le 11 (by norm_num) S hstrip hS
  by_contra hcon
  have hsum : S.card = cnt S 11 := card_eq_sum S hstrip
  have H := hyp_of_card (by norm_num) hstrip hS (by omega) (fun m h1 h2 h3 => by omega)
  obtain ⟨w, -, -, h⟩ := pass_small explore11 hS H (by norm_num) (by omega)
  simp [noW] at h

/-- The point `(p / 4, p % 4)` for every `p` in the list. -/
def ptSet (l : List ℕ) : Finset Pt := (l.map ptOf).toFinset

lemma ptSet_spec (l : List ℕ) (n m : ℕ)
    (h1 : (l.all fun p => decide (1 ≤ p / 4) && decide (p / 4 ≤ n)) = true)
    (h2 : (l.all fun a => l.all fun b => l.all fun c => !isoN a b c) = true) (hn : l.Nodup) (hm : l.length = m) :
    ∃ S : Finset Pt, (∀ P ∈ S, InStrip (n : ℤ) 4 P) ∧ IsoFree (S : Set Pt) ∧ S.card = m := by
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1 h2
  refine ⟨ptSet l, ?_, ?_, ?_⟩
  · intro P hP
    simp only [ptSet, List.mem_toFinset, List.mem_map] at hP
    obtain ⟨p, hp, rfl⟩ := hP
    have := h1 p hp
    simp only [InStrip, ptOf]
    omega
  · intro A hA B hB C hC hi
    simp only [ptSet, List.coe_toFinset, Set.mem_setOf_eq, List.mem_map] at hA hB hC
    obtain ⟨a, ha, rfl⟩ := hA
    obtain ⟨b, hb, rfl⟩ := hB
    obtain ⟨c, hc, rfl⟩ := hC
    have := (isoN_iff a b c).2 hi
    rw [h2 a ha b hb c hc] at this
    exact Bool.false_ne_true this
  · rw [ptSet, List.toFinset_card_of_nodup, List.length_map, hm]
    refine hn.map ?_
    intro a b h
    simp only [ptOf, Prod.mk.injEq] at h
    omega

/-- The value of `T(n,4)`. -/
def T4 (n : ℕ) : ℕ := if n = 1 then 4 else if n = 11 ∨ (15 ≤ n ∧ n % 2 = 1) then n + 1 else n + 2

theorem T4_eq (n : ℕ) (hn : 1 ≤ n) :
    (∃ S : Finset Pt, (∀ P ∈ S, InStrip (n : ℤ) 4 P) ∧ IsoFree (S : Set Pt) ∧ S.card = T4 n) ∧
    ∀ S : Finset Pt, (∀ P ∈ S, InStrip (n : ℤ) 4 P) → IsoFree (S : Set Pt) → S.card ≤ T4 n := by
  rcases Nat.lt_or_ge n 2 with h1 | h2
  · obtain rfl : n = 1 := by omega
    refine ⟨ptSet_spec [4, 5, 6, 7] 1 4 (by decide +kernel) (by decide +kernel) (by decide) rfl, fun S hs _ => ?_⟩
    have : S ⊆ (Finset.Icc (1 : ℤ) 1 ×ˢ Finset.Icc (0 : ℤ) 3) := by
      intro P hP
      have := hs P hP
      simp only [InStrip] at this
      simp only [Finset.mem_product, Finset.mem_Icc]
      omega
    exact (Finset.card_le_card this).trans (by decide)
  by_cases ho : 15 ≤ n ∧ n % 2 = 1
  · rw [show T4 n = n + 1 by unfold T4; rw [if_neg (by omega), if_pos (Or.inr ho)]]
    exact odd_eq n ho.1 ho.2
  by_cases h11 : n = 11
  · subst h11
    refine ⟨?_, card_le_eleven⟩
    obtain ⟨⟨S, hs, hf, hc⟩, -⟩ := Three.wu_odd 11 (by norm_num) (by norm_num)
    refine ⟨S, fun P hP => ?_, hf, hc⟩
    have := hs P hP
    simp only [InStrip] at this ⊢
    omega
  rw [show T4 n = n + 2 by unfold T4; rw [if_neg (by omega), if_neg (by omega)]]
  refine ⟨?_, fun S => card_le n h2 S⟩
  by_cases he : n % 2 = 0 ∧ 6 ≤ n
  · exact (even_eq n he.2 he.1).1
  · have : n < 15 := by omega
    interval_cases n <;> first
      | omega
      | exact ptSet_spec [4, 5, 6, 7] _ _ (by decide +kernel) (by decide +kernel) (by decide) rfl
      | exact ptSet_spec [4, 5, 6, 11, 15] _ _ (by decide +kernel) (by decide +kernel) (by decide) rfl
      | exact ptSet_spec [4, 5, 6, 11, 15, 19] _ _ (by decide +kernel) (by decide +kernel) (by decide) rfl
      | exact ptSet_spec [4, 5, 6, 11, 15, 19, 23] _ _ (by decide +kernel) (by decide +kernel) (by decide) rfl
      | exact ptSet_spec [4, 5, 6, 11, 15, 19, 23, 27, 31] _ _ (by decide +kernel) (by decide +kernel) (by decide) rfl
      | exact ptSet_spec [4, 5, 6, 11, 15, 19, 23, 27, 31, 35, 39] _ _ (by decide +kernel) (by decide +kernel) (by decide) rfl
      | exact ptSet_spec [5, 6, 8, 12, 16, 20, 25, 26, 34, 39, 43, 47, 51, 53, 54] _ _ (by decide +kernel) (by decide +kernel) (by decide) rfl

end Four
end IsoStrip
