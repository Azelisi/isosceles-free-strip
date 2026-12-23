import IsoStrip.Periodic.Families
import Mathlib.ModelTheory.Arithmetic.Presburger.Definability

/-!
# Presburger definable families (Paper B, Theorem 11)
-/

open Finset Pointwise

namespace IsoStrip
namespace Periodic

open Blocks Back

/-- The set `X` is determined by the atoms with parameters `q`. -/
def Det {d : ℕ} (q : ℕ × ℕ × ℕ) (X : Set (Fin d → ℕ)) : Prop :=
  ∀ v w : Fin d → ℕ, E q (fun i => (v i : ℤ)) (fun i => (w i : ℤ)) → v ∈ X → w ∈ X

lemma Det.mono {d : ℕ} {q q' : ℕ × ℕ × ℕ} {X : Set (Fin d → ℕ)} (h : Det q X)
    (hq : q.1 ≤ q'.1 ∧ q.2.1 ≤ q'.2.1 ∧ q.2.2 ∣ q'.2.2) : Det q' X :=
  fun v w hvw => h v w (E_mono hvw hq)

/-- Finitely many parameters have a common refinement. -/
lemma common {ι : Type*} (I : Finset ι) (f : ι → ℕ × ℕ × ℕ) (hf : ∀ i ∈ I, 1 ≤ (f i).2.2) :
    ∃ q : ℕ × ℕ × ℕ, 1 ≤ q.2.2 ∧ ∀ i ∈ I, (f i).1 ≤ q.1 ∧ (f i).2.1 ≤ q.2.1 ∧ (f i).2.2 ∣ q.2.2 :=
  ⟨(I.sup fun i => (f i).1, I.sup fun i => (f i).2.1, ∏ i ∈ I, (f i).2.2), Nat.succ_le_of_lt (Finset.prod_pos hf),
    fun _ hi => ⟨le_sup (f := fun i => (f i).1) hi, le_sup (f := fun i => (f i).2.1) hi, dvd_prod_of_mem _ hi⟩⟩

lemma det_linear {d : ℕ} {X : Set (Fin d → ℕ)} (hX : IsLinearSet X) : ∃ q : ℕ × ℕ × ℕ, 1 ≤ q.2.2 ∧ Det q X := by
  classical
  obtain ⟨a, t, rfl⟩ := isLinearSet_iff.1 hX
  obtain ⟨m, hm⟩ : ∃ m, #t = m := ⟨_, rfl⟩
  let e : Fin m ≃ t := (t.equivFinOfCardEq hm).symm
  have mem : ∀ v : Fin d → ℕ, v ∈ a +ᵥ (AddSubmonoid.closure (t : Set (Fin d → ℕ)) : Set (Fin d → ℕ)) ↔
      ∃ c : Fin m → ℕ, ∀ i, v i = a i + ∑ j, c j * (e j : Fin d → ℕ) i := by
    intro v
    rw [Set.mem_vadd_set]
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨c, rfl⟩ := AddSubmonoid.mem_closure_finset'.1 hu
      refine ⟨fun j => c (e j), fun i => ?_⟩
      rw [vadd_eq_add, Pi.add_apply, Finset.sum_apply, ← e.sum_comp]
      simp
    · rintro ⟨c, hc⟩
      refine ⟨∑ j, c j • (e j : Fin d → ℕ), sum_mem fun j _ => nsmul_mem (AddSubmonoid.subset_closure (e j).2) _, ?_⟩
      funext i
      rw [vadd_eq_add, Pi.add_apply, Finset.sum_apply, hc i]
      simp
  obtain ⟨A, hA⟩ : ∃ A : ℕ, ∀ j i, (e j : Fin d → ℕ) i ≤ A :=
    ⟨univ.sup fun j => univ.sup fun i => (e j : Fin d → ℕ) i, fun j i =>
      (le_sup (f := fun i => (e j : Fin d → ℕ) i) (mem_univ i)).trans
        (le_sup (f := fun j => univ.sup fun i => (e j : Fin d → ℕ) i) (mem_univ j))⟩
  obtain ⟨C, hC⟩ : ∃ C : ℕ, ∀ i, a i ≤ C := ⟨univ.sup a, fun i => le_sup (mem_univ i)⟩
  have hq : 1 ≤ ((A + 1, C + 1, 1) : ℕ × ℕ × ℕ).1 ∧ 1 ≤ ((A + 1, C + 1, 1) : ℕ × ℕ × ℕ).2.2 := ⟨by simp, le_rfl⟩
  refine ⟨up^[m] (A + 1, C + 1, 1), (up_iter_pos hq m).2, fun v w h hv => ?_⟩
  rw [mem] at hv ⊢
  obtain ⟨c, hc⟩ := hv
  obtain ⟨y, hy⟩ := back_iter hq m h fun j => (c j : ℤ)
  have y0 : ∀ j, 0 ≤ y j := fun j => by
    have := E_pos (E_right hy) hq.1 j (c := 1) (by simp)
    omega
  refine ⟨fun j => (y j).toNat, fun i => ?_⟩
  -- the equation for the coordinate `i` consists of two atoms
  have key : ∀ (s : ℤ) (u : Fin d → ℤ) (z : Fin m → ℤ),
      lin (Fin.append (fun l => if l = i then s else 0) fun j => -s * ((e j : Fin d → ℕ) i : ℤ)) (-s * a i) (Fin.append u z) =
        s * (u i - ∑ j, z j * ((e j : Fin d → ℕ) i : ℤ) - a i) := by
    intro s u z
    simp only [lin, Fin.sum_univ_add, Fin.append_left, Fin.append_right, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    rw [mul_sub, mul_sub, mul_sum]
    have : ∀ j, -s * ((e j : Fin d → ℕ) i : ℤ) * z j = -(s * (z j * ((e j : Fin d → ℕ) i : ℤ))) := fun j => by ring
    simp only [this, sum_neg_distrib]; ring
  have atom : ∀ s : ℤ, |s| = 1 → (0 < s * ((v i : ℤ) - ∑ j, (c j : ℤ) * ((e j : Fin d → ℕ) i : ℤ) - a i) ↔
      0 < s * ((w i : ℤ) - ∑ j, y j * ((e j : Fin d → ℕ) i : ℤ) - a i)) := by
    intro s hs
    have := hy.pos (Fin.append (fun l => if l = i then s else 0) fun j => -s * ((e j : Fin d → ℕ) i : ℤ)) (-s * a i)
      (fun l => by
        refine Fin.addCases (fun l => ?_) (fun j => ?_) l
        · rw [Fin.append_left]; split_ifs
          · rw [hs]; push_cast; omega
          · simp; omega
        · rw [Fin.append_right, abs_mul, abs_neg, hs, one_mul, Nat.abs_cast]
          have := hA j i; push_cast; omega) (by
        rw [abs_mul, abs_neg, hs, one_mul, Nat.abs_cast]
        have := hC i; push_cast; omega)
    rwa [key, key] at this
  have a1 := atom 1 (by simp)
  have a2 := atom (-1) (by simp)
  have h0 : (v i : ℤ) - ∑ j, (c j : ℤ) * ((e j : Fin d → ℕ) i : ℤ) - a i = 0 := by
    rw [hc i]; push_cast; ring
  rw [h0] at a1 a2
  have h1 : (w i : ℤ) = a i + ∑ j, y j * ((e j : Fin d → ℕ) i : ℤ) := by omega
  have h2 : ((a i + ∑ j, (y j).toNat * (e j : Fin d → ℕ) i : ℕ) : ℤ) = a i + ∑ j, y j * ((e j : Fin d → ℕ) i : ℤ) := by
    push_cast
    congr 1
    exact sum_congr rfl fun j _ => by rw [Int.toNat_of_nonneg (y0 j)]
  exact_mod_cast h1.trans h2.symm

lemma det_semilinear {d : ℕ} {X : Set (Fin d → ℕ)} (hX : IsSemilinearSet X) : ∃ q : ℕ × ℕ × ℕ, 1 ≤ q.2.2 ∧ Det q X := by
  classical
  obtain ⟨S, hS, rfl⟩ := isSemilinearSet_iff.1 hX
  have : ∀ Y : Set (Fin d → ℕ), ∃ q : ℕ × ℕ × ℕ, Y ∈ S → 1 ≤ q.2.2 ∧ Det q Y := fun Y => by
    by_cases hY : Y ∈ S
    · obtain ⟨q, hq⟩ := det_linear (hS Y hY); exact ⟨q, fun _ => hq⟩
    · exact ⟨0, fun h => absurd h hY⟩
  choose f hf using this
  obtain ⟨q, hq, h⟩ := common S f fun Y hY => (hf Y hY).1
  refine ⟨q, hq, fun v w hvw hv => ?_⟩
  obtain ⟨Y, hY, hvY⟩ := hv
  exact ⟨Y, hY, (hf Y (mem_coe.1 hY)).2.mono (h Y (mem_coe.1 hY)) v w hvw hvY⟩

open FirstOrder Language in
/-- `F` is Presburger definable: for all rows, the set of columns is. -/
def Definable {s : ℕ} (k : ℕ) (F : (Fin s → Pt) → Prop) : Prop :=
  ∀ r : Fin s → Fin k, (Set.univ : Set ℕ).Definable presburger {v : Fin s → ℕ | F fun i => ((v i : ℤ), ((r i : ℕ) : ℤ))}

lemma stable_of_definable {s k : ℕ} {F : (Fin s → Pt) → Prop} (hF : Definable k F) : ∃ q : ℕ × ℕ × ℕ, 1 ≤ q.2.2 ∧ Stable q k F := by
  classical
  have : ∀ r : Fin s → Fin k, ∃ q : ℕ × ℕ × ℕ, 1 ≤ q.2.2 ∧ Det q {v : Fin s → ℕ | F fun i => ((v i : ℤ), ((r i : ℕ) : ℤ))} :=
    fun r => det_semilinear (FirstOrder.Language.presburger.definable_iff_isSemilinearSet.1 (hF r))
  choose f hf using this
  obtain ⟨q, hq, h⟩ := common univ f fun r _ => (hf r).1
  refine ⟨q, hq, fun r hr v w hv hw hvw hFv => ?_⟩
  have := (hf fun i => ⟨(r i).toNat, by have := hr i; omega⟩).2.mono (h _ (mem_univ _)) (fun i => (v i).toNat) (fun i => (w i).toNat)
  have ev : ∀ i, (((v i).toNat : ℕ) : ℤ) = v i := fun i => Int.toNat_of_nonneg (by have := hv i; omega)
  have ew : ∀ i, (((w i).toNat : ℕ) : ℤ) = w i := fun i => Int.toNat_of_nonneg (by have := hw i; omega)
  have er : ∀ i, (((r i).toNat : ℕ) : ℤ) = r i := fun i => Int.toNat_of_nonneg (hr i).1
  simp only [ev, ew, er, Set.mem_ofPred_eq] at this
  exact this hvw hFv

/-- **General families** (Paper B, Theorem 11). Suppose that `F` contains all triangles of type (α) and that some row contains no member
of `F`. Then `n ≤ T F n k ≤ n + C`, where `C` depends only on `k`; if `F` is Presburger definable, then `T F n k - n` is
eventually periodic. -/
theorem general (k : ℕ) : ∃ C : ℕ, ∀ (s : ℕ) (F : (Fin s → Pt) → Prop), HasAlpha k F → FreeRow k F →
    (∀ n, n ≤ T F n k ∧ T F n k ≤ n + C) ∧
    (Definable k F → ∃ n0 p : ℕ, 1 ≤ p ∧ ∀ n, n0 ≤ n → T F (n + p) k = T F n k + p) := by
  obtain ⟨C0, hC0⟩ := large_doubling (2 * (k * k) + 1)
  refine ⟨2 * (k * k) * C0, fun s F hα hr => ⟨fun n => T_le hC0 hα hr n, fun hF => ?_⟩⟩
  obtain ⟨q, hq, hs⟩ := stable_of_definable hF
  exact ⟨(par k C0 s q).2.1 + 1, (par k C0 s q).2.2, par_pos hq, fun n hn => periodic hC0 hq hα hr hs hn⟩

end Periodic
end IsoStrip
