import IsoStrip.Periodic.Families

/-!
# Isosceles triangles as types (α), (β) and finitely many shapes

A set in `k` rows is isosceles-free if it has no triangle of type (α), none of type (β), and no translate of a shape from the
finite list `shapes k`.
-/

open Finset

namespace IsoStrip
namespace Shapes

/-- The shape with apex row `rA`, base rows `rB`, `rC` and horizontal base length `d`: `(a, rA, b, rB, c, rC)`. -/
def sh (rA rB rC d : ℕ) : Option (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  let p := (rA - rC + (rC - rA)) ^ 2
  let q := (rA - rB + (rB - rA)) ^ 2
  if q < p ∧ d * ((p - q) / d) = p - q ∧ (d + (p - q) / d) % 2 = 0 then
    some ((d + (p - q) / d) / 2, rA, 0, rB, d, rC)
  else if p < q ∧ d * ((q - p) / d) = q - p ∧ (d + (q - p) / d) % 2 = 0 then
    if (q - p) / d ≤ d then some ((d - (q - p) / d) / 2, rA, 0, rB, d, rC)
    else some (0, rA, ((q - p) / d - d) / 2, rB, ((q - p) / d - d) / 2 + d, rC)
  else none

def shapes (k : ℕ) : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (List.range k).flatMap fun rA => (List.range k).flatMap fun rB => (List.range k).flatMap fun rC =>
    (List.range (k * k)).filterMap fun d => sh rA rB rC d

lemma mem_shapes {k rA rB rC d : ℕ} (hA : rA < k) (hB : rB < k) (hC : rC < k) (hd : d < k * k) {s} (h : sh rA rB rC d = some s) :
    s ∈ shapes k := by
  simp only [shapes, List.mem_flatMap, List.mem_filterMap, List.mem_range]
  exact ⟨rA, hA, rB, hB, rC, hC, d, hd, h⟩

lemma sq_dist (x y : ℕ) : (((x - y + (y - x)) ^ 2 : ℕ) : ℤ) = ((x : ℤ) - y) ^ 2 := by
  rcases le_total x y with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add]; push_cast [Nat.cast_sub h]; ring
  · rw [Nat.sub_eq_zero_of_le h, add_zero]; push_cast [Nat.cast_sub h]; ring

lemma sq_lt {x y k : ℕ} (hx : x < k) (hy : y < k) : (x - y + (y - x)) ^ 2 < k * k := by
  have : x - y + (y - x) < k := by omega
  nlinarith

/-- An isosceles triangle with unequal heights is a translate of a shape. -/
lemma shape_of {k rA rB rC : ℕ} (hA : rA < k) (hB : rB < k) (hC : rC < k) {xA xB xC : ℤ} (hu : xB < xC)
    (hd : d2 (xA, (rA : ℤ)) (xB, (rB : ℤ)) = d2 (xA, (rA : ℤ)) (xC, (rC : ℤ))) (hv : 2 * xA - xB - xC ≠ 0) :
    ∃ s ∈ shapes k, ∃ x : ℤ, xA = x + s.1 ∧ rA = s.2.1 ∧ xB = x + s.2.2.1 ∧ rB = s.2.2.2.1 ∧ xC = x + s.2.2.2.2.1 ∧ rC = s.2.2.2.2.2 := by
  obtain ⟨p, hp⟩ : ∃ p, (rA - rC + (rC - rA)) ^ 2 = p := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, (rA - rB + (rB - rA)) ^ 2 = q := ⟨_, rfl⟩
  have hp' : (p : ℤ) = ((rA : ℤ) - rC) ^ 2 := by rw [← hp]; exact sq_dist _ _
  have hq' : (q : ℤ) = ((rA : ℤ) - rB) ^ 2 := by rw [← hq]; exact sq_dist _ _
  have pk : p < k * k := hp ▸ sq_lt hA hC
  have qk : q < k * k := hq ▸ sq_lt hA hB
  obtain ⟨d, hd'⟩ : ∃ d : ℕ, (d : ℤ) = xC - xB := ⟨(xC - xB).toNat, by omega⟩
  have d0 : 0 < d := by omega
  have key : (d : ℤ) * (2 * xA - xB - xC) = p - q := by
    rw [hd', hp', hq']; simp only [d2] at hd; linear_combination hd
  rcases lt_or_gt_of_ne hv with hv | hv
  · obtain ⟨e, he⟩ : ∃ e : ℕ, (e : ℤ) = -(2 * xA - xB - xC) := ⟨(-(2 * xA - xB - xC)).toNat, by omega⟩
    have e0 : 0 < e := by omega
    have m : ((d * e : ℕ) : ℤ) = q - p := by push_cast; rw [he]; linear_combination -key
    have de : 0 < d * e := Nat.mul_pos d0 e0
    have m' : q - p = d * e := by omega
    have dv : (q - p) / d = e := by rw [m', Nat.mul_div_cancel_left _ d0]
    have dk : d < k * k := by nlinarith
    by_cases hde : e ≤ d
    · refine ⟨((d - e) / 2, rA, 0, rB, d, rC), mem_shapes hA hB hC dk ?_, xB, ?_, rfl, ?_, rfl, ?_, rfl⟩
      · simp only [sh, hp, hq, dv]
        rw [ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega, by omega⟩, ite_eq_left hde]
      · dsimp only; omega
      · dsimp only; omega
      · dsimp only; omega
    · refine ⟨(0, rA, (e - d) / 2, rB, (e - d) / 2 + d, rC), mem_shapes hA hB hC dk ?_, xA, ?_, rfl, ?_, rfl, ?_, rfl⟩
      · simp only [sh, hp, hq, dv]
        rw [ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega, by omega⟩, ite_eq_right hde]
      · dsimp only; omega
      · dsimp only; omega
      · dsimp only; omega
  · obtain ⟨e, he⟩ : ∃ e : ℕ, (e : ℤ) = 2 * xA - xB - xC := ⟨(2 * xA - xB - xC).toNat, by omega⟩
    have e0 : 0 < e := by omega
    have m : ((d * e : ℕ) : ℤ) = p - q := by push_cast; rw [he]; exact key
    have de : 0 < d * e := Nat.mul_pos d0 e0
    have m' : p - q = d * e := by omega
    have dv : (p - q) / d = e := by rw [m', Nat.mul_div_cancel_left _ d0]
    have dk : d < k * k := by nlinarith
    refine ⟨((d + e) / 2, rA, 0, rB, d, rC), mem_shapes hA hB hC dk ?_, xB, ?_, rfl, ?_, rfl, ?_, rfl⟩
    · simp only [sh, hp, hq, dv]
      rw [ite_eq_left ⟨by omega, by omega, by omega⟩]
    · dsimp only; omega
    · dsimp only; omega
    · dsimp only; omega

/-- The criterion. Points are given by natural numbers. -/
theorem isoFree_of {k : ℕ} {S : Finset (ℕ × ℕ)} (hrow : ∀ P ∈ S, P.2 < k)
    (hα : ∀ a b m y y', (a, y) ∈ S → (b, y) ∈ S → (m, y') ∈ S → a < b → a + b = 2 * m → y' = y)
    (hβ : ∀ c x y y' m, (c, y) ∈ S → (c, y') ∈ S → (x, m) ∈ S → y < y' → y + y' = 2 * m → x = c)
    (hs : ∀ s ∈ shapes k, ∀ x x' x'' : ℕ, (∃ z : ℤ, (x : ℤ) = z + s.1 ∧ (x' : ℤ) = z + s.2.2.1 ∧ (x'' : ℤ) = z + s.2.2.2.2.1) →
      (x, s.2.1) ∈ S → (x', s.2.2.2.1) ∈ S → (x'', s.2.2.2.2.2) ∈ S → False) :
    IsoFree ((S.image fun P : ℕ × ℕ => ((P.1 : ℤ), (P.2 : ℤ)) : Finset Pt) : Set Pt) := by
  -- no triangle with a given apex
  have apex : ∀ A ∈ S, ∀ B ∈ S, ∀ C ∈ S, cross ((A.1 : ℤ), (A.2 : ℤ)) (B.1, B.2) (C.1, C.2) ≠ 0 →
      d2 ((A.1 : ℤ), (A.2 : ℤ)) (B.1, B.2) = d2 ((A.1 : ℤ), (A.2 : ℤ)) (C.1, C.2) → B.1 ≤ C.1 → False := by
    rintro ⟨a, y⟩ hA ⟨b, y'⟩ hB ⟨c, y''⟩ hC hc hd hle
    dsimp only at hc hd hle
    have hd' := hd
    simp only [d2] at hd'
    simp only [cross] at hc
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · -- same column
      have h1 : ((y' : ℤ) - y'') * (y' + y'' - 2 * y) = 0 := by linear_combination hd'
      rcases mul_eq_zero.1 h1 with h | h
      · exact hc (by rw [show (y' : ℤ) = y'' by omega]; ring)
      · rcases Nat.lt_trichotomy y' y'' with h' | h' | h'
        · obtain rfl := hβ b a y' y'' y hB hC hA h' (by omega); exact hc (by ring)
        · exact hc (by rw [h']; ring)
        · obtain rfl := hβ b a y'' y' y hC hB hA h' (by omega); exact hc (by ring)
    · by_cases hv : 2 * (a : ℤ) - b - c = 0
      · have h1 : ((y' : ℤ) - y'') * (y' + y'' - 2 * y) = 0 := by linear_combination hd' + (b - c : ℤ) * hv
        rcases mul_eq_zero.1 h1 with h | h
        · obtain rfl : y' = y'' := by omega
          obtain rfl := hα b c a y' y hB hC hA hlt (by omega)
          exact hc (by ring)
        · exact hc (by linear_combination -((y'' : ℤ) - y) * hv - (c - a : ℤ) * h)
      · obtain ⟨s, h1, z, e1, e2, e3, e4, e5, e6⟩ := shape_of (hrow _ hA) (hrow _ hB) (hrow _ hC) (by exact_mod_cast hlt) hd hv
        dsimp only at e2 e4 e6
        exact hs s h1 a b c ⟨z, e1, e3, e5⟩ (e2 ▸ hA) (e4 ▸ hB) (e6 ▸ hC)
  have apex' : ∀ A ∈ S, ∀ B ∈ S, ∀ C ∈ S, cross ((A.1 : ℤ), (A.2 : ℤ)) (B.1, B.2) (C.1, C.2) ≠ 0 →
      d2 ((A.1 : ℤ), (A.2 : ℤ)) (B.1, B.2) ≠ d2 ((A.1 : ℤ), (A.2 : ℤ)) (C.1, C.2) := by
    intro A hA B hB C hC hc hd
    rcases le_total B.1 C.1 with h | h
    · exact apex A hA B hB C hC hc hd h
    · exact apex A hA C hC B hB (by rw [cross_swap]; exact neg_ne_zero.2 hc) hd.symm h
  intro A hA B hB C hC h
  obtain ⟨A, hA', rfl⟩ := mem_image.1 (mem_coe.1 hA)
  obtain ⟨B, hB', rfl⟩ := mem_image.1 (mem_coe.1 hB)
  obtain ⟨C, hC', rfl⟩ := mem_image.1 (mem_coe.1 hC)
  have h2 := h.rotate
  have h3 := h2.rotate
  rcases h.2 with e | e | e
  · exact apex' A hA' B hB' C hC' h.1 e
  · exact apex' B hB' C hC' A hA' h2.1 e.symm
  · exact apex' C hC' A hA' B hB' h3.1 e

end Shapes
end IsoStrip
