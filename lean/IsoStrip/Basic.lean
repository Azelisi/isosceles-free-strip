import Mathlib.Tactic

/-!
# Basic definitions

Points are `ℤ × ℤ` (column, row). A triple is isosceles if it is not collinear
and two of its three squared side lengths are equal.
-/

namespace IsoStrip

abbrev Pt := ℤ × ℤ

/-- Squared Euclidean distance. -/
def d2 (P Q : Pt) : ℤ := (P.1 - Q.1) ^ 2 + (P.2 - Q.2) ^ 2

/-- Twice the signed area of the triangle `A B C`. -/
def cross (A B C : Pt) : ℤ := (B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1)

/-- `A B C` is a non-degenerate isosceles triangle. -/
def IsIso (A B C : Pt) : Prop :=
  cross A B C ≠ 0 ∧ (d2 A B = d2 A C ∨ d2 B A = d2 B C ∨ d2 C A = d2 C B)

/-- No three points of `S` form a non-degenerate isosceles triangle.
(Non-collinear points are automatically distinct.) -/
def IsoFree (S : Set Pt) : Prop := ∀ A ∈ S, ∀ B ∈ S, ∀ C ∈ S, ¬ IsIso A B C

/-- The strip `[1,n] × [0,k-1]`. -/
def InStrip (n k : ℤ) (P : Pt) : Prop := 1 ≤ P.1 ∧ P.1 ≤ n ∧ 0 ≤ P.2 ∧ P.2 < k

lemma IsoFree.mono {S T : Set Pt} (h : IsoFree T) (hST : S ⊆ T) : IsoFree S :=
  fun A hA B hB C hC => h A (hST hA) B (hST hB) C (hST hC)

/-- Isosceles triangles with apex `A`. -/
lemma isIso_of_apex {A B C : Pt} (hc : cross A B C ≠ 0) (hd : d2 A B = d2 A C) :
    IsIso A B C := ⟨hc, Or.inl hd⟩

lemma not_isIso_of_apex {S : Set Pt} (hS : IsoFree S) {A B C : Pt}
    (hA : A ∈ S) (hB : B ∈ S) (hC : C ∈ S) (hc : cross A B C ≠ 0) : d2 A B ≠ d2 A C :=
  fun hd => hS A hA B hB C hC (isIso_of_apex hc hd)

/-- Translation invariance. -/
lemma isIso_translate (A B C t : Pt) : IsIso (A + t) (B + t) (C + t) ↔ IsIso A B C := by
  simp only [IsIso, cross, d2, Prod.fst_add, Prod.snd_add, add_sub_add_right_eq_sub]

lemma cross_rotate (A B C : Pt) : cross B C A = cross A B C := by simp only [cross]; ring

lemma cross_swap (A B C : Pt) : cross A C B = -cross A B C := by simp only [cross]; ring

lemma IsIso.rotate {A B C : Pt} (h : IsIso A B C) : IsIso B C A := by
  refine ⟨by rw [cross_rotate]; exact h.1, ?_⟩
  rcases h.2 with h | h | h
  · exact Or.inr (Or.inr h)
  · exact Or.inl h.symm
  · exact Or.inr (Or.inl h.symm)

lemma IsIso.swap {A B C : Pt} (h : IsIso A B C) : IsIso A C B := by
  refine ⟨by rw [cross_swap]; exact neg_ne_zero.mpr h.1, ?_⟩
  rcases h.2 with h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

end IsoStrip
