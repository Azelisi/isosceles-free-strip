import IsoStrip.Three.Odd

/-! # Three rows, even `n ≥ 8`: the extremal sets (Paper A, Corollary 10) -/

namespace IsoStrip
namespace Three

def reflSet (T : Finset Pt) : Finset Pt := T.image (fun P => (P.1, 2 - P.2))

theorem ext8 : ((cdata 8).all fun e => phi (cstate e.1 8) != 0 ||
    ((List.range 8).all fun i => patMask e.1 8 (i + 1) == if i = 0 ∨ i = 7 then 3 else 4) ||
    ((List.range 8).all fun i => patMask e.1 8 (i + 1) == if i = 0 ∨ i = 7 then 6 else 1)) = true := by
  decide +kernel

theorem extS : ((sdata 0).all fun e => phi (sstate e.1) != 0 || e.1 == (3, 4, [3]) ||
    e.1 == (6, 1, [6])) = true := by
  decide +kernel

lemma patMask_frame (a b : ℕ) {n x : ℕ} (hn : 2 ≤ n) (h1 : 1 ≤ x) (h2 : x ≤ n) :
    patMask (a, b, [a]) n x = if x = 1 ∨ x = n then a else b := by
  unfold patMask
  simp only [List.length_singleton]
  by_cases hx1 : x = 1
  · simp [hx1]
  by_cases hxn : x = n
  · subst hxn; simp [hx1, show ¬ x + 1 ≤ x by omega]
  · simp [hx1, hxn, show x + 1 ≤ n by omega]

lemma eq_of_colMask {n : ℕ} {S T : Finset Pt} (hS : ∀ P ∈ S, InStrip (n : ℤ) 3 P)
    (hT : ∀ P ∈ T, InStrip (n : ℤ) 3 P)
    (h : ∀ x : ℕ, 1 ≤ x → x ≤ n → colMask S (x : ℤ) = colMask T (x : ℤ)) : S = T := by
  have key : ∀ (A B : Finset Pt), (∀ P ∈ A, InStrip (n : ℤ) 3 P) →
      (∀ x : ℕ, 1 ≤ x → x ≤ n → colMask A (x : ℤ) = colMask B (x : ℤ)) → ∀ P ∈ A, P ∈ B := by
    intro A B hA hAB P hP
    obtain ⟨h1, h2, h3, h4⟩ := hA P hP
    obtain ⟨x, y⟩ := P
    simp only at h1 h2 h3 h4
    have ex : ((x.toNat : ℕ) : ℤ) = x := Int.toNat_of_nonneg (by omega)
    have ey : ((y.toNat : ℕ) : ℤ) = y := Int.toNat_of_nonneg h3
    have hy : y.toNat < 3 := by omega
    have hb := (testBit_colMask A (x.toNat : ℤ) hy).2 (by rw [ex, ey]; exact hP)
    rw [hAB x.toNat (by omega) (by omega)] at hb
    have := (testBit_colMask B (x.toNat : ℤ) hy).1 hb
    rwa [ex, ey] at this
  ext P
  exact ⟨key S T hS h P, key T S hT (fun x h1 h2 => (h x h1 h2).symm) P⟩

lemma colMask_lowerSet {n x : ℕ} (hn : 6 ≤ n) (h1 : 1 ≤ x) (h2 : x ≤ n) :
    colMask (lowerSet (n : ℤ)) (x : ℤ) = if x = 1 ∨ x = n then 3 else 4 := by
  unfold colMask
  simp only [mem_lowerSet, Prod.mk.injEq]
  by_cases hx1 : x = 1
  · subst hx1; simp
  by_cases hxn : x = n
  · subst hxn; simp [hx1]
  · have : ¬ ((x : ℤ) = 1) := by omega
    have : ¬ ((x : ℤ) = n) := by omega
    simp [*]
    omega

lemma colMask_reflSet {n x : ℕ} (hn : 6 ≤ n) (h1 : 1 ≤ x) (h2 : x ≤ n) :
    colMask (reflSet (lowerSet (n : ℤ))) (x : ℤ) = if x = 1 ∨ x = n then 6 else 1 := by
  have hm : ∀ y : ℤ, ((x : ℤ), y) ∈ reflSet (lowerSet (n : ℤ)) ↔ ((x : ℤ), 2 - y) ∈ lowerSet (n : ℤ) := by
    intro y
    simp only [reflSet, Finset.mem_image]
    constructor
    · rintro ⟨⟨a, b⟩, hab, he⟩
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      simpa using hab
    · intro h
      exact ⟨((x : ℤ), 2 - y), h, by simp⟩
  unfold colMask
  simp only [hm, mem_lowerSet, Prod.mk.injEq]
  by_cases hx1 : x = 1
  · subst hx1; simp
  by_cases hxn : x = n
  · subst hxn; simp [hx1]
  · have : ¬ ((x : ℤ) = 1) := by omega
    have : ¬ ((x : ℤ) = n) := by omega
    simp [*]
    omega

/-- For even `n ≥ 8` the only isosceles-free sets with `n + 2` points in three rows are the frame
`lowerSet n` and its reflection. -/
theorem extremal_even (n : ℕ) (hn : 8 ≤ n) (he : n % 2 = 0) (S : Finset Pt)
    (hstrip : ∀ P ∈ S, InStrip (n : ℤ) 3 P) (hS : IsoFree (S : Set Pt)) (hcard : S.card = n + 2) :
    S = lowerSet (n : ℤ) ∨ S = reflSet (lowerSet (n : ℤ)) := by
  obtain ⟨htight, hend⟩ := tight_all S hS hstrip hcard
  have hinv : ∀ L, L ≤ n → Inv S L := by
    intro L
    induction L with
    | zero => intro _; exact inv_zero S
    | succ L ih => intro hL; exact inv_step S hstrip hS (ih (by omega)) (htight L (by omega))
  have hstripL := lowerSet_strip (n := (n : ℤ)) (by omega)
  have hstripR : ∀ P ∈ reflSet (lowerSet (n : ℤ)), InStrip (n : ℤ) 3 P := by
    intro P hP
    simp only [reflSet, Finset.mem_image] at hP
    obtain ⟨Q, hQ, rfl⟩ := hP
    have := hstripL Q hQ
    simp only [InStrip] at this ⊢
    omega
  have finish : ∀ a b : ℕ, (∀ x : ℕ, 1 ≤ x → x ≤ n → colMask S (x : ℤ) = if x = 1 ∨ x = n then a else b) →
      (a = 3 ∧ b = 4) ∨ (a = 6 ∧ b = 1) → S = lowerSet (n : ℤ) ∨ S = reflSet (lowerSet (n : ℤ)) := by
    rintro a b hm (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · left
      exact eq_of_colMask hstrip hstripL fun x h1 h2 => by rw [hm x h1 h2, colMask_lowerSet (by omega) h1 h2]
    · right
      exact eq_of_colMask hstrip hstripR fun x h1 h2 => by rw [hm x h1 h2, colMask_reflSet (by omega) h1 h2]
  rcases hinv n le_rfl with ⟨hn8, e, he8, hM⟩ | ⟨hn9, e, he9, hM⟩
  · have hn' : n = 8 := by omega
    subst hn'
    have hc := ext8
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hc
    rw [state_eq S hstrip hM] at hend
    rcases hc e he8 with (h | h) | h
    · exact absurd hend h
    · refine finish 3 4 (fun x h1 h2 => ?_) (Or.inl ⟨rfl, rfl⟩)
      rw [hM x h1 h2]
      have := h (x - 1) (by omega)
      rw [show x - 1 + 1 = x by omega] at this
      rw [this]
      by_cases hx : x = 1 ∨ x = 8 <;> simp only [hx, ite_true, ite_false] <;> split_ifs <;> omega
    · refine finish 6 1 (fun x h1 h2 => ?_) (Or.inr ⟨rfl, rfl⟩)
      rw [hM x h1 h2]
      have := h (x - 1) (by omega)
      rw [show x - 1 + 1 = x by omega] at this
      rw [this]
      by_cases hx : x = 1 ∨ x = 8 <;> simp only [hx, ite_true, ite_false] <;> split_ifs <;> omega
  · rw [he] at he9
    have hc := extS
    simp only [List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hc
    rw [state_eq S hstrip hM, cstate_sstate (by omega)] at hend
    rcases hc e he9 with (h | h) | h
    · exact absurd hend h
    · exact finish 3 4 (fun x h1 h2 => by rw [hM x h1 h2, h, patMask_frame _ _ (by omega) h1 h2])
        (Or.inl ⟨rfl, rfl⟩)
    · exact finish 6 1 (fun x h1 h2 => by rw [hM x h1 h2, h, patMask_frame _ _ (by omega) h1 h2])
        (Or.inr ⟨rfl, rfl⟩)

end Three
end IsoStrip
