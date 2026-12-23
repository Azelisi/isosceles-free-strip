import IsoStrip.Periodic.Main
import IsoStrip.Bounded.AddComb

/-!
# Isosceles triangles in rectangular lattices (Paper B, Corollary 14)

Triangles in `ℤ × ℤ` that are isosceles for the distance `√((x-x')² + lam (y-y')²)`, with a real `lam > 0`. The case `lam = 1`
is the usual problem.
-/

open Finset

namespace IsoStrip
namespace Periodic

open Blocks Back

/-- Squared distance in the lattice with `1 × √lam` cells. -/
def dl (lam : ℝ) (P Q : Pt) : ℝ := ((P.1 - Q.1 : ℤ) : ℝ) ^ 2 + lam * ((P.2 - Q.2 : ℤ) : ℝ) ^ 2

/-- Non-degenerate isosceles triangles for this distance. -/
def Rect (lam : ℝ) (P : Fin 3 → Pt) : Prop :=
  cross (P 0) (P 1) (P 2) ≠ 0 ∧
    (dl lam (P 0) (P 1) = dl lam (P 0) (P 2) ∨ dl lam (P 1) (P 0) = dl lam (P 1) (P 2) ∨ dl lam (P 2) (P 0) = dl lam (P 2) (P 1))

/-- The usual isosceles triangles. -/
def Iso (P : Fin 3 → Pt) : Prop := IsIso (P 0) (P 1) (P 2)

lemma rect_one (P : Fin 3 → Pt) : Rect 1 P ↔ Iso P := by
  have e : ∀ A B : Pt, dl 1 A B = (d2 A B : ℤ) := fun A B => by unfold dl d2; push_cast; ring
  unfold Rect Iso IsIso
  simp only [e, Int.cast_inj]

lemma free_iso {S : Set Pt} : Free Iso S ↔ IsoFree S := by
  refine ⟨fun h A hA B hB C hC => h ![A, B, C] (fun i => ?_), fun h P hP => h _ (hP 0) _ (hP 1) _ (hP 2)⟩
  fin_cases i <;> assumption

lemma rect_alpha (lam : ℝ) (k : ℕ) : HasAlpha k (Rect lam) := by
  intro a b m y y' _ _ hab hm hy _ _ _ _
  refine ⟨![(m, y'), (a, y), (b, y)], ⟨?_, Or.inl ?_⟩, fun i => ?_⟩
  · have : cross (m, y') (a, y) (b, y) = (y - y') * (a - b) := by simp only [cross]; ring
    change cross (m, y') (a, y) (b, y) ≠ 0
    rw [this]; exact mul_ne_zero (sub_ne_zero.2 hy.symm) (sub_ne_zero.2 hab)
  · have : m - b = -(m - a) := by omega
    simp [dl]
    have h : (m : ℝ) - b = -(m - a) := by exact_mod_cast this
    rw [h]; ring
  · fin_cases i <;> simp

lemma rect_row (lam : ℝ) {k : ℕ} (hk : 1 ≤ k) : FreeRow k (Rect lam) :=
  ⟨0, le_rfl, by exact_mod_cast hk, fun P hP h => h.1 (by simp [cross, hP])⟩

/-- Products of two linear forms with a small value. -/
lemma prod_stable {C : ℕ} {u v u' v' : ℤ} (hu : ∀ c : ℤ, |c| ≤ C → (0 < u + c ↔ 0 < u' + c))
    (hv : ∀ c : ℤ, |c| ≤ C → (0 < v + c ↔ 0 < v' + c)) {g : ℝ} (hg : |g| + 1 ≤ C) (h : (u : ℝ) * v = g) : (u' : ℝ) * v' = g := by
  have C1 : (1 : ℤ) ≤ C := by
    have : (1 : ℝ) ≤ C := by linarith [abs_nonneg g]
    exact_mod_cast this
  have eq : ∀ {z z' : ℤ}, (∀ c : ℤ, |c| ≤ C → (0 < z + c ↔ 0 < z' + c)) → |z| + 1 ≤ C → z' = z := by
    intro z z' hz h
    have h' := abs_le.1 (show |z| ≤ C - 1 by omega)
    have a1 := hz (-z) (by rw [abs_neg]; omega)
    have a2 := hz (-z + 1) (abs_le.2 ⟨by omega, by omega⟩)
    omega
  by_cases u0 : u = 0
  · have := eq hu (by rw [u0]; simpa using C1)
    rw [this]; exact by rw [u0] at h ⊢; simpa using h
  by_cases v0 : v = 0
  · have := eq hv (by rw [v0]; simpa using C1)
    rw [this]; exact by rw [v0] at h ⊢; simpa using h
  have hh : |u| * |v| + 1 ≤ C := by
    have : ((|u| * |v| + 1 : ℤ) : ℝ) ≤ C := by
      push_cast; rw [← abs_mul, h]; exact hg
    exact_mod_cast this
  have u1 := Int.one_le_abs u0
  have v1 := Int.one_le_abs v0
  rw [eq hu (by nlinarith), eq hv (by nlinarith)]
  exact h

/-- The parameters of the family `Rect lam`, `lam ≤ L`. -/
def rq (L k : ℕ) : ℕ × ℕ × ℕ := (2 * k + 4, L * (k * k) + 1, 1)

lemma rect_stable {lam : ℝ} (hl : 0 ≤ lam) {L : ℕ} (hL : lam ≤ L) (k : ℕ) : Stable (rq L k) k (Rect lam) := by
  intro r hr v w _ _ h hF
  have A4 : (4 : ℤ) ≤ (rq L k).1 := by unfold rq; push_cast; omega
  have Ak : (2 * k : ℤ) ≤ (rq L k).1 := by unfold rq; push_cast; omega
  -- equality of two sides is a condition on a product
  have side : ∀ i j l : Fin 3, dl lam (v i, r i) (v j, r j) = dl lam (v i, r i) (v l, r l) →
      dl lam (w i, r i) (w j, r j) = dl lam (w i, r i) (w l, r l) := by
    intro i j l e
    have f1 : ∀ c : ℤ, |c| ≤ (rq L k).2.1 → (0 < (v l - v j) + c ↔ 0 < (w l - w j) + c) :=
      fun c hc => E_sub h (by unfold rq; dsimp only; omega) l j hc
    have f2 : ∀ c : ℤ, |c| ≤ (rq L k).2.1 → (0 < (2 * v i - v j - v l) + c ↔ 0 < (2 * w i - w j - w l) + c) := by
      intro c hc
      have key : ∀ u : Fin 3 → ℤ, lin (fun z => 2 * (if z = i then 1 else 0) - (if z = j then 1 else 0) - (if z = l then 1 else 0)) c u
          = (2 * u i - u j - u l) + c := by
        intro u; simp [lin, sub_mul, sum_sub_distrib]
      have := h.pos (fun z => 2 * (if z = i then 1 else 0) - (if z = j then 1 else 0) - (if z = l then 1 else 0)) c (fun z => by
        refine le_trans ?_ A4
        split_ifs <;> norm_num) hc
      rwa [key, key] at this
    have key : ∀ u : Fin 3 → ℤ, dl lam (u i, r i) (u j, r j) - dl lam (u i, r i) (u l, r l) =
        ((u l - u j : ℤ) : ℝ) * ((2 * u i - u j - u l : ℤ) : ℝ) - lam * (((r i - r l) ^ 2 - (r i - r j) ^ 2 : ℤ) : ℝ) := by
      intro u; unfold dl; push_cast; ring
    have hg : |lam * (((r i - r l) ^ 2 - (r i - r j) ^ 2 : ℤ) : ℝ)| + 1 ≤ ((rq L k).2.1 : ℕ) := by
      have b : |(r i - r l) ^ 2 - (r i - r j) ^ 2| ≤ (k * k : ℤ) := by
        have i1 := hr i; have i2 := hr j; have i3 := hr l
        have s1 : (r i - r l) ^ 2 ≤ k * k := by nlinarith
        have s2 : (r i - r j) ^ 2 ≤ k * k := by nlinarith
        have := sq_nonneg (r i - r l); have := sq_nonneg (r i - r j)
        rw [abs_le]; constructor <;> linarith
      have b' : |(((r i - r l) ^ 2 - (r i - r j) ^ 2 : ℤ) : ℝ)| ≤ (k * k : ℝ) := by exact_mod_cast b
      rw [abs_mul, abs_of_nonneg hl]
      unfold rq; push_cast
      have := mul_le_mul hL b' (abs_nonneg _) (Nat.cast_nonneg L)
      push_cast at this
      linarith
    have := prod_stable f1 f2 hg (by have := key v; linarith)
    have := key w; linarith
  refine ⟨fun hc => hF.1 ?_, ?_⟩
  · have key : ∀ (e : ℤ) (u : Fin 3 → ℤ), lin ![e * (r 1 - r 2), e * (r 2 - r 0), e * (r 0 - r 1)] 0 u =
        e * cross (u 0, r 0) (u 1, r 1) (u 2, r 2) := by
      intro e u; simp [lin, Fin.sum_univ_three, cross]; ring
    have hc' : cross (w 0, r 0) (w 1, r 1) (w 2, r 2) = 0 := hc
    have at' : ∀ e : ℤ, |e| ≤ 1 → (0 < e * cross (v 0, r 0) (v 1, r 1) (v 2, r 2) ↔ 0 < e * cross (w 0, r 0) (w 1, r 1) (w 2, r 2)) := by
      intro e he
      rw [← key, ← key]
      have b : ∀ i j, |e * (r i - r j)| ≤ (rq L k).1 := fun i j => by
        have i1 := hr i; have i2 := hr j
        rw [abs_mul]
        have : |r i - r j| ≤ k := abs_le.2 ⟨by omega, by omega⟩
        nlinarith [abs_nonneg e, abs_nonneg (r i - r j)]
      refine h.pos _ _ (fun i => ?_) (by simp)
      fin_cases i
      · exact b 1 2
      · exact b 2 0
      · exact b 0 1
    have a1 := at' 1 (by simp)
    have a2 := at' (-1) (by simp)
    rw [hc'] at a1 a2
    change cross (v 0, r 0) (v 1, r 1) (v 2, r 2) = 0
    omega
  · rcases hF.2 with e | e | e
    · exact Or.inl (side 0 1 2 e)
    · exact Or.inr (Or.inl (side 1 0 2 e))
    · exact Or.inr (Or.inr (side 2 0 1 e))

/-- **Rectangular lattices** (Paper B, Corollary 14): the excess is bounded independently of `lam`, and eventually periodic. -/
theorem rect_lattice (k : ℕ) (hk : 1 ≤ k) : ∃ C : ℕ, ∀ lam : ℝ, 0 < lam →
    (∀ n, n ≤ T (Rect lam) n k ∧ T (Rect lam) n k ≤ n + C) ∧
    ∃ n0 p : ℕ, 1 ≤ p ∧ ∀ n, n0 ≤ n → T (Rect lam) (n + p) k = T (Rect lam) n k + p := by
  obtain ⟨C0, hC0⟩ := large_doubling (2 * (k * k) + 1)
  refine ⟨2 * (k * k) * C0, fun lam hl => ⟨fun n => T_le hC0 (rect_alpha lam k) (rect_row lam hk) n, ?_⟩⟩
  obtain ⟨L, hL⟩ := exists_nat_ge lam
  exact ⟨(par k C0 3 (rq L k)).2.1 + 1, (par k C0 3 (rq L k)).2.2, par_pos le_rfl, fun n hn =>
    periodic hC0 le_rfl (rect_alpha lam k) (rect_row lam hk) (rect_stable hl.le hL k) hn⟩

lemma T_iso (n k : ℕ) : T Iso n k = T (Rect 1) n k := by
  rw [show Rect 1 = Iso from funext fun P => propext (rect_one P)]

lemma iso_row {k : ℕ} (hk : 1 ≤ k) : FreeRow k Iso := by
  rw [← show Rect 1 = Iso from funext fun P => propext (rect_one P)]; exact rect_row 1 hk

/-- `T Iso n k` is the largest size of an isosceles-free subset of `[1,n] × [0,k)`. -/
theorem T_iso_spec {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (∃ S : Finset Pt, (∀ P ∈ S, InStrip n k P) ∧ IsoFree (S : Set Pt) ∧ #S = T Iso n k) ∧
    ∀ S : Finset Pt, (∀ P ∈ S, InStrip n k P) → IsoFree (S : Set Pt) → #S ≤ T Iso n k := by
  refine ⟨?_, fun S h1 h2 => le_T h1 (free_iso.2 h2)⟩
  obtain ⟨S, h1, h2, h3⟩ := exists_T (iso_row hk) n
  exact ⟨S, h1, free_iso.1 h2, h3⟩

/-- **Eventual periodicity of the excess** (Paper B, Theorem 13). -/
theorem eventually_periodic (k : ℕ) (hk : 1 ≤ k) :
    ∃ n0 p : ℕ, 1 ≤ p ∧ ∀ n, n0 ≤ n → T Iso (n + p) k = T Iso n k + p := by
  obtain ⟨C, h⟩ := rect_lattice k hk
  simpa only [T_iso] using (h 1 one_pos).2

end Periodic
end IsoStrip
