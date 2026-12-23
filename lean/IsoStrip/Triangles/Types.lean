import IsoStrip.Basic

/-!
# Paper A, Lemma 3 — isosceles triangles in a strip of height three

Each listed triple is a non-degenerate isosceles triangle. Signs `ε, δ ∈ {±1}`.
-/

namespace IsoStrip

macro "iso_tac" : tactic => `(tactic| (
  refine ⟨?_, ?_⟩
  · simp only [cross]; ring_nf; try omega
  · simp only [d2]
    first | (left; ring1) | (right; left; ring1) | (right; right; ring1)))

/-- Triangles of type (α): `(z,y')` is the apex of an isosceles triangle on
`(p,y),(q,y)` whenever `p + q = 2z`, `p ≠ q`, `y' ≠ y`. -/
lemma shadow_isIso {p q z y y' : ℤ} (hpq : p ≠ q) (hz : p + q = 2 * z) (hy : y' ≠ y) :
    IsIso (z, y') (p, y) (q, y) := by
  refine isIso_of_apex ?_ ?_
  · simp only [cross]
    have : (p - z) * (y - y') - (y - y') * (q - z) = (y - y') * (p - q) := by ring
    rw [this]
    exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hy)) (sub_ne_zero.mpr hpq)
  · simp only [d2]
    have : z - q = -(z - p) := by linarith
    rw [this]; ring

/-- (I) -/
theorem types_I {p q z y y' : ℤ} (hpq : p ≠ q) (hz : p + q = 2 * z) (hy : y' ≠ y) :
    IsIso (p, y) (q, y) (z, y') :=
  (shadow_isIso hpq hz hy).rotate

/-- (II) -/
theorem types_II_a {x y ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    IsIso (x, y) (x, y + 1) (x + ε, y) := by
  rcases hε with rfl | rfl <;> iso_tac

theorem types_II_b {x y ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    IsIso (x, y) (x, y + 1) (x + ε, y + 1) := by
  rcases hε with rfl | rfl <;> iso_tac

/-- (III) -/
theorem types_III_a {x ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    IsIso (x, 0) (x, 2) (x + 2 * ε, 0) := by
  rcases hε with rfl | rfl <;> iso_tac

theorem types_III_b {x ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    IsIso (x, 0) (x, 2) (x + 2 * ε, 2) := by
  rcases hε with rfl | rfl <;> iso_tac

/-- (IV) -/
theorem types_IV {x z : ℤ} (hz : z ≠ x) : IsIso (x, 0) (x, 2) (z, 1) := by
  refine ⟨?_, Or.inr (Or.inr ?_)⟩
  · simp only [cross]; ring_nf; omega
  · simp only [d2]; ring

/-- (V) -/
theorem types_V_a {x ε δ : ℤ} (hε : ε = 1 ∨ ε = -1) (hδ : δ = 1 ∨ δ = -1) :
    IsIso (x, 0) (x + 2 * ε, 1) (x + δ, 2) := by
  rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> iso_tac

theorem types_V_b {x ε δ : ℤ} (hε : ε = 1 ∨ ε = -1) (hδ : δ = 1 ∨ δ = -1) :
    IsIso (x, 2) (x + 2 * ε, 1) (x + δ, 0) := by
  rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> iso_tac

end IsoStrip
