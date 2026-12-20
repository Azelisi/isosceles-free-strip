import IsoStrip.Basic

/-!
# Elementary lemmas: shadow (lem:shadow) and vertical pair (lem:vpair)
-/

namespace IsoStrip

/-- Core of `lem:shadow`: `(z,y')` is the apex of an isosceles triangle on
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

/-- `lem:shadow`. -/
theorem shadow {S : Set Pt} (hS : IsoFree S) {p q y z y' : ℤ}
    (hp : (p, y) ∈ S) (hq : (q, y) ∈ S) (hpq : p ≠ q) (hz : p + q = 2 * z)
    (h : (z, y') ∈ S) : y' = y := by
  by_contra hy
  exact hS _ h _ hp _ hq (shadow_isIso hpq hz hy)

/-- `lem:shadow`, second part: a column that is a midpoint for two different rows is empty. -/
theorem shadow_two_rows {S : Set Pt} (hS : IsoFree S) {p q p' q' y₁ y₂ z : ℤ}
    (hp : (p, y₁) ∈ S) (hq : (q, y₁) ∈ S) (hpq : p ≠ q) (hz : p + q = 2 * z)
    (hp' : (p', y₂) ∈ S) (hq' : (q', y₂) ∈ S) (hpq' : p' ≠ q') (hz' : p' + q' = 2 * z)
    (hy : y₁ ≠ y₂) (y : ℤ) : (z, y) ∉ S := fun h =>
  hy ((shadow hS hp hq hpq hz h).symm.trans (shadow hS hp' hq' hpq' hz' h))

/-- `lem:vpair`: if `(x,m-h),(x,m+h) ∈ S` with `h ≥ 1`, every point of row `m` lies in column `x`. -/
theorem vpair {S : Set Pt} (hS : IsoFree S) {x m h x' : ℤ} (hh : 1 ≤ h)
    (h1 : (x, m - h) ∈ S) (h2 : (x, m + h) ∈ S) (h3 : (x', m) ∈ S) : x' = x := by
  by_contra hx
  refine hS _ h3 _ h1 _ h2 (isIso_of_apex ?_ ?_)
  · simp only [cross]
    have : (x - x') * (m + h - m) - (m - h - m) * (x - x') = 2 * h * (x - x') := by ring
    rw [this]
    exact mul_ne_zero (by positivity) (sub_ne_zero.mpr (Ne.symm hx))
  · simp only [d2]; ring

end IsoStrip
