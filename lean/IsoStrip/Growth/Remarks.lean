import IsoStrip.Periodic.Families
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Two rows (Paper B, Lemma 2), the limit of the constraints of type (α) (Paper B, Proposition 24), appending a run (Paper B, Proposition 23)
-/

open Finset

namespace IsoStrip
namespace Remarks

/-- A set of `m ≥ 2` integers of the same parity has at least `2m - 3` midpoints. -/
lemma card_mid {X M : Finset ℤ} (hX : ∀ x ∈ X, ∀ y ∈ X, (x - y) % 2 = 0) (h2 : 2 ≤ #X)
    (hM : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → ∀ m, a + b = 2 * m → m ∈ M) : 2 * #X ≤ #M + 3 := by
  have hne : X.Nonempty := card_pos.1 (by omega)
  obtain ⟨u, hu⟩ : ∃ u, X.min' hne = u := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, X.max' hne = v := ⟨_, rfl⟩
  have uX : u ∈ X := hu ▸ X.min'_mem hne
  have vX : v ∈ X := hv ▸ X.max'_mem hne
  have lo : ∀ x ∈ X, u ≤ x := fun x hx => hu ▸ X.min'_le x hx
  have hi : ∀ x ∈ X, x ≤ v := fun x hx => hv ▸ X.le_max' x hx
  have huv : u ≠ v := by
    rintro rfl
    have : X ⊆ {u} := fun x hx => mem_singleton.2 (le_antisymm (hi x hx) (lo x hx))
    have := card_le_card this
    rw [card_singleton] at this; omega
  have c1 : #((X.erase u).image fun x => (u + x) / 2) = #X - 1 := by
    rw [card_image_of_injOn, card_erase_of_mem uX]
    intro x hx y hy h
    have a := hX x (mem_of_mem_erase hx) u uX
    have b := hX y (mem_of_mem_erase hy) u uX
    dsimp only at h; omega
  have c2 : #(((X.erase u).erase v).image fun x => (x + v) / 2) = #X - 2 := by
    rw [card_image_of_injOn, card_erase_of_mem (mem_erase.2 ⟨huv.symm, vX⟩), card_erase_of_mem uX]
    · omega
    intro x hx y hy h
    have a := hX x (mem_of_mem_erase (mem_of_mem_erase hx)) v vX
    have b := hX y (mem_of_mem_erase (mem_of_mem_erase hy)) v vX
    dsimp only at h; omega
  have dis : Disjoint ((X.erase u).image fun x => (u + x) / 2) (((X.erase u).erase v).image fun x => (x + v) / 2) := by
    refine disjoint_left.2 fun z hz hz' => ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
    obtain ⟨y, hy, h⟩ := mem_image.1 hz'
    rw [mem_erase] at hx hy
    rw [mem_erase] at hy
    have a := hX x hx.2 u uX
    have b := hX y hy.2.2 v vX
    have := lo y hy.2.2
    have := hi x hx.2
    omega
  have sub : ((X.erase u).image fun x => (u + x) / 2) ∪ (((X.erase u).erase v).image fun x => (x + v) / 2) ⊆ M := by
    refine union_subset (fun z hz => ?_) fun z hz => ?_
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
      rw [mem_erase] at hx
      have a := hX x hx.2 u uX
      exact hM u uX x hx.2 hx.1.symm _ (by omega)
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
      rw [mem_erase, mem_erase] at hx
      have a := hX x hx.2.2 v vX
      exact hM x hx.2.2 v vX hx.1 _ (by omega)
  have := card_le_card sub
  rw [card_union_of_disjoint dis, c1, c2] at this
  omega

/-- **Two rows** (Paper B, Lemma 2): two rows contain together at most `n + 3` points. Only triangles of type (α) are used. -/
theorem two_rows {n k : ℕ} {S : Finset Pt} (hSin : ∀ P ∈ S, InStrip n k P) (hS : AlphaFree (S : Set Pt)) {y y' : ℤ} (hy : y ≠ y') :
    #(S.filter fun P => P.2 = y) + #(S.filter fun P => P.2 = y') ≤ n + 3 := by
  classical
  have cols : ∀ z : ℤ, #(S.filter fun P => P.2 = z) = #((Icc 1 (n : ℤ)).filter fun x => (x, z) ∈ S) := by
    intro z
    refine card_nbij' (fun P => P.1) (fun x => (x, z)) (fun P hP => ?_) (fun x hx => ?_) (fun P hP => ?_) fun x _ => rfl
    · rw [mem_coe, mem_filter] at hP
      have := hSin P hP.1; simp only [InStrip] at this
      rw [mem_coe, mem_filter, mem_Icc]
      exact ⟨⟨this.1, this.2.1⟩, by rw [← hP.2]; exact hP.1⟩
    · rw [mem_coe, mem_filter] at hx
      rw [mem_coe, mem_filter]; exact ⟨hx.2, rfl⟩
    · rw [mem_coe, mem_filter] at hP
      exact Prod.ext rfl hP.2.symm
  rw [cols, cols]
  obtain ⟨A, hA⟩ : ∃ A, ((Icc 1 (n : ℤ)).filter fun x => (x, y) ∈ S) = A := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, ((Icc 1 (n : ℤ)).filter fun x => (x, y') ∈ S) = B := ⟨_, rfl⟩
  rw [hA, hB]
  have mA : ∀ x ∈ A, (1 ≤ x ∧ x ≤ n) ∧ (x, y) ∈ S := fun x hx => by rw [← hA, mem_filter, mem_Icc] at hx; exact hx
  have mB : ∀ x ∈ B, (x, y') ∈ S := fun x hx => by rw [← hB, mem_filter] at hx; exact hx.2
  have BI : B ⊆ Icc 1 (n : ℤ) := hB ▸ filter_subset _ _
  have cI : #(Icc 1 (n : ℤ)) = n := by rw [Int.card_Icc]; omega
  obtain ⟨X, hXA, hXp, hXc⟩ : ∃ X ⊆ A, (∀ x ∈ X, ∀ z ∈ X, (x - z) % 2 = 0) ∧ #A ≤ 2 * #X := by
    have h := card_filter_add_card_filter_not (s := A) fun x : ℤ => x % 2 = 0
    rcases le_total #(A.filter fun x : ℤ => x % 2 = 0) #(A.filter fun x : ℤ => ¬ x % 2 = 0) with hle | hle
    · exact ⟨A.filter fun x : ℤ => ¬ x % 2 = 0, filter_subset _ _, fun x hx z hz => by rw [mem_filter] at hx hz; omega, by omega⟩
    · exact ⟨A.filter fun x : ℤ => x % 2 = 0, filter_subset _ _, fun x hx z hz => by rw [mem_filter] at hx hz; omega, by omega⟩
  by_cases h2 : 2 ≤ #X
  · have key := card_mid (M := Icc 1 (n : ℤ) \ B) hXp h2 fun a ha b hb hab m hm => by
      have a1 := mA a (hXA ha)
      have b1 := mA b (hXA hb)
      rw [mem_sdiff, mem_Icc]
      exact ⟨by omega, fun hmB => hS a b m y y' hab hm hy.symm (mem_coe.2 a1.2) (mem_coe.2 b1.2) (mem_coe.2 (mB m hmB))⟩
    rw [card_sdiff_of_subset BI, cI] at key
    have := card_le_card BI
    omega
  · have := card_le_card BI
    omega

/-- `k` copies of a set without three-term progressions have no triangle of type (α). -/
lemma copies (N k : ℕ) : ∃ S : Finset Pt, (∀ P ∈ S, InStrip N k P) ∧ AlphaFree (S : Set Pt) ∧ #S = k * rothNumberNat N := by
  obtain ⟨t, ht, hc, hf⟩ := rothNumberNat_spec N
  refine ⟨(t ×ˢ range k).image fun P : ℕ × ℕ => ((P.1 : ℤ) + 1, (P.2 : ℤ)), fun P hP => ?_, fun a b m y y' hab hm _ ha hb hc' => ?_, ?_⟩
  · obtain ⟨Q, hQ, rfl⟩ := mem_image.1 hP
    rw [mem_product, mem_range] at hQ
    have := mem_range.1 (ht hQ.1)
    simp only [InStrip]; omega
  · have get : ∀ x z : ℤ, (x, z) ∈ (((t ×ˢ range k).image fun P : ℕ × ℕ => ((P.1 : ℤ) + 1, (P.2 : ℤ)) : Finset Pt) : Set Pt) →
        ∃ i ∈ t, (i : ℤ) + 1 = x := fun x z h => by
      obtain ⟨Q, hQ, h⟩ := mem_image.1 (mem_coe.1 h)
      exact ⟨Q.1, (mem_product.1 hQ).1, (Prod.mk.inj h).1⟩
    obtain ⟨i, hi, rfl⟩ := get _ _ ha
    obtain ⟨j, hj, rfl⟩ := get _ _ hb
    obtain ⟨l, hl, rfl⟩ := get _ _ hc'
    have := hf (mem_coe.2 hi) (mem_coe.2 hl) (mem_coe.2 hj) (by omega)
    omega
  · rw [card_image_of_injective, card_product, card_range, hc, mul_comm]
    intro P Q h
    have h1 := (Prod.mk.inj h).1
    have h2 := (Prod.mk.inj h).2
    exact Prod.ext (by omega) (by exact_mod_cast h2)

open Real in
/-- **The constraints of type (α) alone** (Paper B, Proposition 24) allow an excess of at least `exp((log k)^2 / 64)`. -/
theorem alpha_excess {k : ℕ} (hk : 27 ≤ k) : ∃ (n : ℕ) (S : Finset Pt), (∀ P ∈ S, InStrip n k P) ∧ AlphaFree (S : Set Pt) ∧
    (n : ℝ) + exp (log k ^ 2 / 64) ≤ #S := by
  have hk' : (27 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨L, hL⟩ : ∃ L, log (k : ℝ) = L := ⟨_, rfl⟩
  have L3 : 3 ≤ L := by
    rw [← hL, le_log_iff_exp_le (by linarith)]
    have e : exp 3 = exp 1 ^ 3 := by rw [← exp_natCast_mul]; norm_num
    rw [e]
    calc exp 1 ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ (exp_pos 1).le (by linarith [exp_one_lt_d9]) 3
      _ ≤ k := by linarith
  have ek : exp L = k := by rw [← hL, exp_log (by linarith)]
  obtain ⟨N, hN⟩ : ∃ N, ⌊exp (L ^ 2 / 64)⌋₊ = N := ⟨_, rfl⟩
  have x1 : 1 ≤ exp (L ^ 2 / 64) := one_le_exp (by positivity)
  have N1 : (1 : ℝ) ≤ N := by exact_mod_cast hN ▸ Nat.le_floor (by simpa using x1)
  have N2 : (N : ℝ) ≤ exp (L ^ 2 / 64) := hN ▸ Nat.floor_le (exp_pos _).le
  have N3 : exp (L ^ 2 / 64) < N + 1 := hN ▸ Nat.lt_floor_add_one _
  have sq : √(log N) ≤ L / 8 := by
    refine sqrt_le_iff.2 ⟨by linarith, ?_⟩
    calc log N ≤ L ^ 2 / 64 := (log_le_iff_le_exp (by linarith)).2 N2
      _ = (L / 8) ^ 2 := by ring
  obtain ⟨S, h1, h2, h3⟩ := copies N k
  refine ⟨N, S, h1, h2, ?_⟩
  rw [h3, hL]
  push_cast
  have b := Behrend.roth_lower_bound (N := N)
  have e1 : exp (-(L / 2)) ≤ exp (-4 * √(log N)) := exp_le_exp.2 (by linarith)
  have e2 : (N : ℝ) * exp (-(L / 2)) ≤ rothNumberNat N := (mul_le_mul_of_nonneg_left e1 (by linarith)).trans b
  have e3 : (k : ℝ) * (N * exp (-(L / 2))) = N * exp (L / 2) := by
    rw [← ek, mul_left_comm, ← exp_add]; ring_nf
  have e4 : (3 : ℝ) ≤ exp (L / 2) := by
    have h := quadratic_le_exp_of_nonneg (show 0 ≤ L / 2 by linarith)
    nlinarith
  have e5 := mul_le_mul_of_nonneg_left e2 (show (0 : ℝ) ≤ k by linarith)
  rw [e3] at e5
  nlinarith

/-- Appending a run in a new row, in the columns `n + g + 1, …, N`. -/
def app (S : Finset Pt) (k n g N : ℕ) : Finset Pt := S ∪ (Icc ((n : ℤ) + g + 1) N).image fun x => (x, (k : ℤ))

lemma mem_app {S : Finset Pt} {k n g N : ℕ} {P : Pt} : P ∈ app S k n g N ↔ P ∈ S ∨ ((n : ℤ) + g + 1 ≤ P.1 ∧ P.1 ≤ N ∧ P.2 = k) := by
  rw [app, mem_union, mem_image]
  refine or_congr_right ⟨?_, fun h => ⟨P.1, mem_Icc.2 ⟨h.1, h.2.1⟩, Prod.ext rfl h.2.2.symm⟩⟩
  rintro ⟨x, hx, rfl⟩
  exact ⟨(mem_Icc.1 hx).1, (mem_Icc.1 hx).2, rfl⟩

lemma app_strip {S : Finset Pt} {k n g N : ℕ} (hS : ∀ P ∈ S, InStrip n k P) (hN : n + g ≤ N) : ∀ P ∈ app S k n g N, InStrip N (k + 1 : ℕ) P := by
  intro P hP
  rcases mem_app.1 hP with h | h
  · have := hS P h
    simp only [InStrip] at this ⊢; push_cast; omega
  · simp only [InStrip]; push_cast; omega

lemma app_card {S : Finset Pt} {k n g N : ℕ} (hS : ∀ P ∈ S, InStrip n k P) (hN : n + g ≤ N) : #(app S k n g N) + n + g = #S + N := by
  have d : Disjoint S ((Icc ((n : ℤ) + g + 1) N).image fun x => (x, (k : ℤ))) := disjoint_left.2 fun P h h' => by
    obtain ⟨x, _, rfl⟩ := mem_image.1 h'
    have := hS _ h
    simp only [InStrip] at this; omega
  rw [app, card_union_of_disjoint d, card_image_of_injective _ fun a b h => (Prod.mk.inj h).1, Int.card_Icc]
  omega

/-- **The constraints of type (α) alone, all large `n`** (Paper B, Proposition 24). -/
theorem alpha_excess_eventually {k : ℕ} (hk : 27 ≤ k) : ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
    ∃ S : Finset Pt, (∀ P ∈ S, InStrip n (k + 1 : ℕ) P) ∧ AlphaFree (S : Set Pt) ∧ (n : ℝ) + Real.exp (Real.log k ^ 2 / 64) ≤ #S := by
  obtain ⟨m, S, h1, h2, h3⟩ := alpha_excess hk
  refine ⟨m, fun n hn => ⟨app S k m 0 n, app_strip h1 (by omega), fun a b c y y' hab hc hy ha hb hc' => ?_, ?_⟩⟩
  · rw [mem_coe, mem_app] at ha hb hc'
    dsimp only at ha hb hc'
    have str : ∀ x z : ℤ, (x, z) ∈ S → x ≤ m ∧ z < k := fun x z h => by
      have := h1 _ h; simp only [InStrip] at this; omega
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · have a1 := str _ _ ha
      have b1 := str _ _ hb
      rcases hc' with hc' | hc'
      · exact h2 a b c y y' hab hc hy (mem_coe.2 ha) (mem_coe.2 hb) (mem_coe.2 hc')
      · push_cast at hc'; omega
    · have := str _ _ ha; omega
    · have := str _ _ hb; omega
    · rcases hc' with hc' | hc'
      · have := str _ _ hc'; push_cast at ha hb; omega
      · omega
  · have := app_card h1 (show m + 0 ≤ n by omega)
    have : (#(app S k m 0 n) : ℝ) + m = #S + n := by exact_mod_cast (by omega : #(app S k m 0 n) + m = #S + n)
    linarith

lemma far_eq {u w a b K : ℤ} (h : u ^ 2 + a ^ 2 = w ^ 2 + b ^ 2) (ha : |a| ≤ K) (hb : |b| ≤ K) (hf : K * K < |u| ∨ K * K < |w|) :
    u ^ 2 = w ^ 2 := by
  have a2 : a ^ 2 ≤ K * K := by rw [← sq_abs]; nlinarith [abs_nonneg a]
  have b2 : b ^ 2 ≤ K * K := by rw [← sq_abs]; nlinarith [abs_nonneg b]
  have u0 := abs_nonneg u
  have w0 := abs_nonneg w
  rw [← sq_abs u, ← sq_abs w] at h ⊢
  rcases lt_trichotomy |u| |w| with hl | hl | hl
  · have : |u| + |w| ≤ |w| ^ 2 - |u| ^ 2 := by nlinarith
    rcases hf with hf | hf <;> linarith [sq_nonneg a, sq_nonneg b]
  · rw [hl]
  · have : |u| + |w| ≤ |u| ^ 2 - |w| ^ 2 := by nlinarith
    rcases hf with hf | hf <;> linarith [sq_nonneg a, sq_nonneg b]

lemma app_free {S : Finset Pt} {k n N : ℕ} (hS : ∀ P ∈ S, InStrip n k P) (hf : IsoFree (S : Set Pt)) : IsoFree (app S k n (k * k) N : Set Pt) := by
  have key : ∀ A ∈ app S k n (k * k) N, ∀ B ∈ app S k n (k * k) N, ∀ C ∈ app S k n (k * k) N, cross A B C ≠ 0 → d2 A B ≠ d2 A C := by
    intro A hA B hB C hC hc hd
    have cls : ∀ P ∈ app S k n (k * k) N, (P ∈ S ∧ 1 ≤ P.1 ∧ P.1 ≤ n ∧ 0 ≤ P.2 ∧ P.2 < k) ∨ (P ∉ S ∧ (n : ℤ) + k * k + 1 ≤ P.1 ∧ P.2 = k) := by
      intro P hP
      by_cases h : P ∈ S
      · exact Or.inl ⟨h, hS P h⟩
      · rcases mem_app.1 hP with h' | h'
        · exact absurd h' h
        · push_cast at h'; exact Or.inr ⟨h, by omega, h'.2.2⟩
    have hA := cls A hA
    have hB := cls B hB
    have hC := cls C hC
    by_cases all : A ∈ S ∧ B ∈ S ∧ C ∈ S
    · exact hf A (mem_coe.2 all.1) B (mem_coe.2 all.2.1) C (mem_coe.2 all.2.2) (isIso_of_apex hc hd)
    by_cases run : A.2 = k ∧ B.2 = k ∧ C.2 = k
    · exact hc (by simp only [cross, run.1, run.2.1, run.2.2]; ring)
    have kk : (0 : ℤ) ≤ (k : ℤ) * k := by positivity
    have rows : (0 ≤ A.2 ∧ A.2 ≤ k) ∧ (0 ≤ B.2 ∧ B.2 ≤ k) ∧ (0 ≤ C.2 ∧ C.2 ≤ k) := by omega
    have far : (k : ℤ) * k < |A.1 - B.1| ∨ (k : ℤ) * k < |A.1 - C.1| := by
      simp only [lt_abs]
      rcases hA with hA | hA <;> rcases hB with hB | hB <;> rcases hC with hC | hC <;>
        first | exact (all ⟨hA.1, hB.1, hC.1⟩).elim | exact (run ⟨hA.2.2, hB.2.2, hC.2.2⟩).elim | omega
    simp only [d2] at hd
    have e1 := far_eq hd (abs_le.2 ⟨by omega, by omega⟩) (abs_le.2 ⟨by omega, by omega⟩) far
    have e2 : (A.2 - B.2) ^ 2 = (A.2 - C.2) ^ 2 := by linarith
    simp only [cross] at hc
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 e1 with h1 | h1 <;> rcases sq_eq_sq_iff_eq_or_eq_neg.1 e2 with h2 | h2
    · exact hc (by rw [show B.1 = C.1 by omega, show B.2 = C.2 by omega]; ring)
    · rcases hA with hA | hA <;> rcases hB with hB | hB <;> rcases hC with hC | hC <;>
        first | exact all ⟨hA.1, hB.1, hC.1⟩ | exact run ⟨hA.2.2, hB.2.2, hC.2.2⟩ | omega
    · rcases hA with hA | hA <;> rcases hB with hB | hB <;> rcases hC with hC | hC <;>
        first | exact all ⟨hA.1, hB.1, hC.1⟩ | exact run ⟨hA.2.2, hB.2.2, hC.2.2⟩ | omega
    · exact hc (by rw [show B.1 = 2 * A.1 - C.1 by omega, show B.2 = 2 * A.2 - C.2 by omega]; ring)
  intro A hA B hB C hC h
  rw [mem_coe] at hA hB hC
  rcases h.2 with e | e | e
  · exact key A hA B hB C hC h.1 e
  · exact key B hB C hC A hA h.rotate.1 e.symm
  · exact key C hC A hA B hB h.rotate.rotate.1 e

open Periodic in
/-- **The excess for one `n` survives for all large `N`** (Paper B, Proposition 23). -/
theorem append_run {k n N : ℕ} (hk : 1 ≤ k) (hN : n + k * k ≤ N) : T Iso n k + N ≤ T Iso N (k + 1) + n + k * k := by
  obtain ⟨S, h1, h2, h3⟩ := exists_T (iso_row hk) n
  have := le_T (F := Iso) (app_strip h1 hN) (free_iso.2 (app_free h1 (free_iso.1 h2)))
  have := app_card h1 hN
  omega

end Remarks
end IsoStrip
