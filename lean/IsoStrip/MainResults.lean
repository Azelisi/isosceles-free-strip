import IsoStrip.Two.Main
import IsoStrip.Three.Extremal
import IsoStrip.Four.Small
import IsoStrip.Four.EvenSets
import IsoStrip.Five.Main
import IsoStrip.Bounded.RunsAll
import IsoStrip.Periodic.Formula
import IsoStrip.Periodic.Presburger
import IsoStrip.Growth.Rate
import IsoStrip.Growth.Examples
import IsoStrip.Growth.Remarks
import IsoStrip.Growth.Upper

/-!
# The main theorems of the two papers

This file is meant to be read. It states the main theorems with as few definitions as possible; every proof only refers to the
file where the work is done. To check that a theorem says what the paper says, read `IsoStrip/Basic.lean` (points, isosceles
triangles, the grid), the three definitions below, and the statement.

* Paper A: *Isosceles-free subsets of grids with few rows*
* Paper B: *Isosceles-free subsets of long grids: bounded excess and eventual periodicity*
-/

open Finset

namespace IsoStrip
namespace MainResults

/-- `S` is an isosceles-free subset of the grid with columns `1, …, n` and rows `0, …, k - 1`. -/
def FreeIn (n k : ℕ) (S : Finset Pt) : Prop := (∀ P ∈ S, InStrip n k P) ∧ IsoFree (S : Set Pt)

/-- `T(n,k)`: the largest size of an isosceles-free subset of the grid with `n` columns and `k` rows. -/
noncomputable def maxSize (n k : ℕ) : ℕ := sSup {m | ∃ S : Finset Pt, FreeIn n k S ∧ #S = m}

/-- `E(k) = e`, where `E(k)` is the upper limit of `T(n,k) - n` for `n → ∞`. -/
def LimitExcess (k e : ℕ) : Prop := (∃ n₀, ∀ n, n₀ ≤ n → maxSize n k ≤ n + e) ∧ ∀ m, ∃ n, m ≤ n ∧ maxSize n k = n + e

/-! ### Auxiliary facts: the maximum is attained -/

lemma card_le_mul {n k : ℕ} {S : Finset Pt} (h : FreeIn n k S) : #S ≤ n * k := by
  have : S ⊆ (Icc 1 (n : ℤ)) ×ˢ (Ico 0 (k : ℤ)) := fun P hP => by
    have := h.1 P hP; simp only [InStrip] at this; simp only [mem_product, mem_Icc, mem_Ico]; omega
  simpa using card_le_card this

/-- `maxSize n k` is the size of some isosceles-free subset, and no isosceles-free subset is larger. -/
theorem maxSize_isGreatest (n k : ℕ) : IsGreatest {m | ∃ S : Finset Pt, FreeIn n k S ∧ #S = m} (maxSize n k) := by
  have hb : BddAbove {m | ∃ S : Finset Pt, FreeIn n k S ∧ #S = m} := ⟨n * k, by rintro _ ⟨S, h, rfl⟩; exact card_le_mul h⟩
  exact ⟨Nat.sSup_mem ⟨0, ∅, ⟨by simp, by intro A hA; simp at hA⟩, rfl⟩ hb, fun _ hm => le_csSup hb hm⟩

lemma le_maxSize {n k : ℕ} {S : Finset Pt} (h : FreeIn n k S) : #S ≤ maxSize n k := (maxSize_isGreatest n k).2 ⟨S, h, rfl⟩

lemma exists_max (n k : ℕ) : ∃ S : Finset Pt, FreeIn n k S ∧ #S = maxSize n k := (maxSize_isGreatest n k).1

lemma maxSize_eq {n k t : ℕ} (h : (∃ S : Finset Pt, (∀ P ∈ S, InStrip n k P) ∧ IsoFree (S : Set Pt) ∧ #S = t) ∧
    ∀ S : Finset Pt, (∀ P ∈ S, InStrip n k P) → IsoFree (S : Set Pt) → #S ≤ t) : maxSize n k = t := by
  obtain ⟨⟨S, h1, h2, h3⟩, h4⟩ := h
  obtain ⟨U, hU, hc⟩ := exists_max n k
  exact le_antisymm (hc ▸ h4 U hU.1 hU.2) (h3 ▸ le_maxSize ⟨h1, h2⟩)

lemma maxSize_eq_T {k : ℕ} (hk : 1 ≤ k) (n : ℕ) : maxSize n k = Periodic.T Periodic.Iso n k := maxSize_eq (Periodic.T_iso_spec hk n)

/-! ### Paper A: exact values -/

/-- One row: `T(n,1) = n`. -/
theorem one_row (n : ℕ) : maxSize n 1 = n := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S, h, hc⟩ := exists_max n 1
    simpa [hc] using card_le_mul h
  · have h : FreeIn n 1 ((Icc 1 (n : ℤ)).image fun x => (x, 0)) := by
      constructor
      · intro P hP
        simp only [mem_image, mem_Icc] at hP
        obtain ⟨x, hx, rfl⟩ := hP
        simp only [InStrip]; omega
      · intro A hA B hB C hC h
        simp only [coe_image, Set.mem_image] at hA hB hC
        obtain ⟨a, -, rfl⟩ := hA; obtain ⟨b, -, rfl⟩ := hB; obtain ⟨c, -, rfl⟩ := hC
        exact h.1 (by simp [cross])
    have := le_maxSize h
    rwa [card_image_of_injective _ (fun a b e => by simpa using e), Int.card_Icc, show ((n : ℤ) + 1 - 1).toNat = n by omega] at this

/-- Two rows (Paper A, Theorem 4): `T(n,2) = n` for `n ≥ 4`. -/
theorem two_rows (n : ℕ) (hn : 4 ≤ n) : maxSize n 2 = n := maxSize_eq (IsoStrip.Three.two_rows n hn)

/-- **Wu's conjecture for three rows** (Paper A, Theorem 1): for `n ≥ 5`, `T(n,3)` is `n + 2` if `n` is even and `n + 1` if `n` is odd. -/
theorem three_rows (n : ℕ) (hn : 5 ≤ n) : maxSize n 3 = if n % 2 = 0 then n + 2 else n + 1 := maxSize_eq (Three.wu n hn)

/-- Three rows, extremal sets (Paper A, Corollary 10): for even `n ≥ 8` the sets with `n + 2` points are exactly
`Three.lowerSet n = {(1,0), (1,1), (n,0), (n,1)} ∪ {(x,2) : 2 ≤ x ≤ n - 1}` and its reflection. -/
theorem three_rows_extremal (n : ℕ) (hn : 8 ≤ n) (he : n % 2 = 0) (S : Finset Pt) :
    (FreeIn n 3 S ∧ #S = n + 2) ↔ S = Three.lowerSet n ∨ S = (Three.lowerSet n).image (fun P => (P.1, 2 - P.2)) := by
  constructor
  · rintro ⟨hS, hc⟩
    exact Three.extremal_even n hn he S hS.1 hS.2 hc
  · have h1 := Three.lowerSet_strip (n := n) (by omega)
    have h2 := Three.lowerSet_isoFree (n := n) (by omega) (by exact_mod_cast Nat.even_iff.2 he)
    have h3 : #(Three.lowerSet n) = n + 2 := by exact_mod_cast Three.lowerSet_card (n := n) (by omega)
    rintro (rfl | rfl)
    · exact ⟨⟨h1, h2⟩, h3⟩
    · refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro P hP
        obtain ⟨Q, hQ, rfl⟩ := mem_image.1 hP
        have := h1 Q hQ
        simp only [InStrip] at this ⊢; push_cast at this ⊢; omega
      · intro A hA B hB C hC h
        simp only [coe_image, Set.mem_image] at hA hB hC
        obtain ⟨a, ha, rfl⟩ := hA; obtain ⟨b, hb, rfl⟩ := hB; obtain ⟨c, hc, rfl⟩ := hC
        refine h2 a ha b hb c hc ⟨fun h0 => h.1 ?_, ?_⟩
        · simp only [cross] at h0 ⊢; linear_combination -h0
        · simpa only [d2, sub_sub_sub_cancel_left, sub_sq_comm] using h.2
      · rw [card_image_of_injective _ (fun a b e => by simp only [Prod.mk.injEq] at e; ext <;> omega), h3]

/-- **Four rows** (Paper A, Theorem 2; it contains Theorems 12 and 13). -/
theorem four_rows (n : ℕ) (hn : 1 ≤ n) :
    maxSize n 4 = if n = 1 then 4 else if n = 11 ∨ (15 ≤ n ∧ n % 2 = 1) then n + 1 else n + 2 := maxSize_eq (Four.T4_eq n hn)

/-- Four rows, extremal sets (Paper A, Theorem 14): for even `n ≥ 14` exactly `2n + 16` sets have `n + 2` points.
The list of these sets is `IsoStrip.Four.extremal`. -/
theorem four_rows_extremal (n : ℕ) (hn : 14 ≤ n) (he : n % 2 = 0) : {S : Finset Pt | FreeIn n 4 S ∧ #S = n + 2}.ncard = 2 * n + 16 := by
  have := Four.extremal_card n hn he
  simp only [← and_assoc] at this
  exact this

/-- The list of these sets: `Four.codes n` contains `2n + 16` codes, and `Four.wset n d` is the set with code `d`. -/
theorem four_rows_extremal_list (n : ℕ) (hn : 14 ≤ n) (he : n % 2 = 0) (S : Finset Pt) :
    (FreeIn n 4 S ∧ #S = n + 2) ↔ ∃ d ∈ Four.codes n, S = Four.wset n d := and_assoc.trans (Four.extremal n hn he S)

/-- **Five rows** (Paper A, Theorem 17): the values of `T(n,5) - n` for `n = 1, …, 21`, and `T(n,5) = n + 2` for `n ≥ 22`. -/
theorem five_rows (n : ℕ) (hn : 1 ≤ n) : maxSize n 5 =
    n + if n ≤ 21 then [4, 3, 3, 3, 3, 3, 3, 4, 3, 4, 3, 3, 2, 3, 2, 2, 3, 2, 3, 2, 3].getD (n - 1) 0 else 2 := by
  rw [maxSize_eq (Five.T5_eq n hn), Five.T5]
  split_ifs with h
  · interval_cases n <;> rfl
  · rw [List.getD_eq_default _ _ (by simp; omega)]

/-! ### Paper B: any number of rows -/

/-- **The excess is bounded** (Paper B, Theorem 4): `T(n,k) ≤ n + C` with a constant `C` that depends only on `k`. -/
theorem bounded (k : ℕ) : ∃ C : ℕ, ∀ n : ℕ, maxSize n k ≤ n + C := by
  obtain ⟨C, hC⟩ := bounded_excess k
  refine ⟨C, fun n => ?_⟩
  obtain ⟨S, hS, hc⟩ := exists_max n k
  exact hc ▸ hC n S hS.1 hS.2

/-- Block structure (Paper B, Theorem 8): there are `B` and `p`, depending only on `k`, such that for every isosceles-free set with at
least `n` points the columns `1, …, n` are divided into `B` intervals `t i < x ≤ t (i + 1)`; each is a single column (or empty), or has one point in every
column, and in each interval the rows of the points in column `x` depend only on `x` modulo `p`. -/
theorem blocks (k : ℕ) : ∃ B p : ℕ, 1 ≤ p ∧ ∀ (n : ℕ) (S : Finset Pt), FreeIn n k S → n ≤ #S →
    ∃ t : ℕ → ℤ, t 0 = 0 ∧ t B = n ∧ (∀ i, t i ≤ t (i + 1)) ∧
      (∀ i < B, t (i + 1) = t i + 1 ∨ ∀ x, t i < x → x ≤ t (i + 1) → ∃! y, (x, y) ∈ S) ∧
      ∀ i < B, ∀ x x' y, t i < x → x ≤ t (i + 1) → t i < x' → x' ≤ t (i + 1) → (p : ℤ) ∣ x - x' → (x, y) ∈ S → (x', y) ∈ S := by
  obtain ⟨C, hC⟩ := large_doubling (2 * (k * k) + 1)
  refine ⟨Blocks.num k C, Blocks.per k, Blocks.per_pos k, fun n S hS hn => ?_⟩
  obtain ⟨t, h⟩ := Blocks.structure_thm hC n S hS.1 hS.2.alphaFree hn
  exact ⟨t, h.zero, h.last, h.mono, h.kind, h.peri⟩

/-- **Eventual periodicity** (Paper B, Theorem 13): for every `k` there are `n₀` and `p ≥ 1` with `T(n+p,k) = T(n,k) + p` for all `n ≥ n₀`. -/
theorem eventually_periodic (k : ℕ) (hk : 1 ≤ k) : ∃ n₀ p : ℕ, 1 ≤ p ∧ ∀ n, n₀ ≤ n → maxSize (n + p) k = maxSize n k + p := by
  simpa only [maxSize_eq_T hk] using Periodic.eventually_periodic k hk

/-- **Computability** (Paper B, Theorem 15): `T(n,k)`, a threshold `N k`, a period `P k` and `E(k)` are primitive recursive functions. -/
theorem computable : ∃ (t : ℕ → ℕ → ℕ) (N P E : ℕ → ℕ), Primrec₂ t ∧ Primrec N ∧ Primrec P ∧ Primrec E ∧ ∀ k, 1 ≤ k →
    (∀ n, t n k = maxSize n k) ∧ 1 ≤ P k ∧ (∀ n, N k ≤ n → maxSize (n + P k) k = maxSize n k + P k) ∧ LimitExcess k (E k) := by
  obtain ⟨h1, N, P, h2, h3, h4⟩ := Effective.effective
  obtain ⟨E, h5, h6⟩ := Effective.excess_computable
  refine ⟨_, N, P, E, h1, h2, h3, h5, fun k hk => ?_⟩
  simp only [LimitExcess, maxSize_eq_T hk, implies_true, true_and]
  exact ⟨(h4 k hk).1, (h4 k hk).2, h6 k hk⟩

/-- Rectangular lattices (Paper B, Corollary 14): the same for cells `1 × √lam`, with a bound that does not depend on `lam`. -/
theorem rectangular (k : ℕ) (hk : 1 ≤ k) : ∃ C : ℕ, ∀ lam : ℝ, 0 < lam →
    (∀ n, n ≤ Periodic.T (Periodic.Rect lam) n k ∧ Periodic.T (Periodic.Rect lam) n k ≤ n + C) ∧
    ∃ n₀ p : ℕ, 1 ≤ p ∧ ∀ n, n₀ ≤ n → Periodic.T (Periodic.Rect lam) (n + p) k = Periodic.T (Periodic.Rect lam) n k + p :=
  Periodic.rect_lattice k hk

/-- General forbidden families (Paper B, Theorems 11 and 17, bounds and periodicity). `Periodic.T F n k` is the largest size of a subset
of the grid that contains no member of the family `F` of `s`-tuples of points. -/
theorem general_families (k : ℕ) : ∃ C : ℕ, ∀ (s : ℕ) (F : (Fin s → Pt) → Prop), Periodic.HasAlpha k F → Periodic.FreeRow k F →
    (∀ n, n ≤ Periodic.T F n k ∧ Periodic.T F n k ≤ n + C) ∧
    (Periodic.Definable k F → ∃ n₀ p : ℕ, 1 ≤ p ∧ ∀ n, n₀ ≤ n → Periodic.T F (n + p) k = Periodic.T F n k + p) := Periodic.general k

/-- **Growth, one end** (Paper B, Theorem 18(a)): if `P` is a nonempty set of odd primes with `max P < √2 min P` and `k > max P`, then
`T(n,k) ≥ n + |P| - 1` for all `n ≥ 1`. -/
theorem growth_one_end (P : Finset ℕ) (hP : P.Nonempty) (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (close : ∀ p ∈ P, ∀ q ∈ P, p ^ 2 < 2 * q ^ 2)
    (k : ℕ) (hk : ∀ p ∈ P, p < k) (n : ℕ) (hn : 1 ≤ n) : n + #P ≤ maxSize n k + 1 := by
  obtain ⟨m, hm, hmin⟩ := P.exists_min_image id hP
  have hE : Growth.End P ((m : ℤ) ^ 2) := ⟨fun p hp => (prime p hp).1, fun p hp => (prime p hp).1.eq_two_or_odd.resolve_left (prime p hp).2,
    fun p hp => by exact_mod_cast close p hp m hm, fun p hp => by exact_mod_cast Nat.pow_le_pow_left (hmin p hp) 2⟩
  have hm2 := (prime m hm).1.two_le
  have := hk m hm
  obtain ⟨S, h1, h2, h3⟩ := Growth.growth (K := (k : ℤ) - 1) hE (by nlinarith) (by omega) (fun p hp => by have := hk p hp; omega) n hn
  have := le_maxSize (n := n) (k := k) ⟨fun A hA => by simpa using h1 A hA, h2⟩
  omega

/-- **Growth, two ends** (Paper B, Theorem 18(b)): if moreover `Q` is such a set and `max Q + 2 < min P`, then
`T(n,k) ≥ n + |P| + |Q| - 2` for all large `n`. -/
theorem growth_two_ends (P Q : Finset ℕ) (hP : P.Nonempty) (hQ : Q.Nonempty) (primeP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (primeQ : ∀ p ∈ Q, p.Prime ∧ p ≠ 2) (closeP : ∀ p ∈ P, ∀ q ∈ P, p ^ 2 < 2 * q ^ 2) (closeQ : ∀ p ∈ Q, ∀ q ∈ Q, p ^ 2 < 2 * q ^ 2)
    (sep : ∀ p ∈ P, ∀ q ∈ Q, q + 2 < p) (k : ℕ) (hk : ∀ p ∈ P, p < k) : ∃ n₀, ∀ n, n₀ ≤ n → n + #P + #Q ≤ maxSize n k + 2 := by
  have mk : ∀ R : Finset ℕ, R.Nonempty → (∀ p ∈ R, p.Prime ∧ p ≠ 2) → (∀ p ∈ R, ∀ q ∈ R, p ^ 2 < 2 * q ^ 2) →
      ∃ c : ℤ, 1 ≤ c ∧ Growth.End R c := by
    intro R hR pr cl
    obtain ⟨m, hm, hmin⟩ := R.exists_min_image id hR
    have hm2 := (pr m hm).1.two_le
    exact ⟨(m : ℤ) ^ 2, by nlinarith, fun p hp => (pr p hp).1, fun p hp => (pr p hp).1.eq_two_or_odd.resolve_left (pr p hp).2,
      fun p hp => by exact_mod_cast cl p hp m hm, fun p hp => by exact_mod_cast Nat.pow_le_pow_left (hmin p hp) 2⟩
  obtain ⟨c, hc, hE⟩ := mk P hP primeP closeP
  obtain ⟨d, hd, hF⟩ := mk Q hQ primeQ closeQ
  obtain ⟨p, hp⟩ := hP
  have := hk p hp
  have := (primeP p hp).1.two_le
  obtain ⟨n₀, h⟩ := Growth.growth_two_eventually (K := (k : ℤ) - 1) hE hF hc hd
    (by obtain ⟨q, hq⟩ := hQ; have := sep p hp q hq; omega) sep (fun p hp => by have := hk p hp; omega) (fun q hq => by have := sep p hp q hq; omega)
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨S, h1, h2, h3⟩ := h n hn
  have := le_maxSize (n := n) (k := k) ⟨fun A hA => by simpa using h1 A hA, h2⟩
  omega

/-- **The excess grows at least like `k / log k`** (Paper B, Theorem 18, with some constant `c > 0` instead of `1/2`). -/
theorem growth_rate : ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ n : ℕ, 1 ≤ n → (n : ℝ) + c * (k / Real.log k) ≤ maxSize n k := by
  obtain ⟨c, hc, K, h⟩ := Growth.growth_rate
  refine ⟨c, hc, K, fun k hk n hn => ?_⟩
  obtain ⟨S, h1, h2, h3⟩ := h k hk n hn
  exact h3.trans (by exact_mod_cast le_maxSize ⟨h1, h2⟩)

/-- Seven rows (Paper B, Proposition 20). -/
theorem seven_rows (n : ℕ) (hn : 18 ≤ n) (he : n % 2 = 0) : n + 4 ≤ maxSize n 7 := by
  rw [maxSize_eq_T (by norm_num)]; exact Examples.seven hn he

/-- Nine rows (Paper B, Proposition 21). -/
theorem nine_rows (n : ℕ) (hn : 32 ≤ n) (he : n % 2 = 0) : n + 5 ≤ maxSize n 9 := by
  rw [maxSize_eq_T (by norm_num)]; exact Examples.nine hn he

/-- A large excess for one `n` survives for all large `N` with one more row (Paper B, Proposition 23). -/
theorem append_row (n N k : ℕ) (hk : 1 ≤ k) (hN : n + k * k ≤ N) : maxSize n k + N ≤ maxSize N (k + 1) + n + k * k := by
  rw [maxSize_eq_T hk, maxSize_eq_T (by omega)]; exact Remarks.append_run hk hN

/-- Upper bound for the excess (Paper B, end of Section 6), **conditional**: `Upper.StrongRoth` is the theorem of Kelley–Meka and
Bloom–Sisask on sets without three-term progressions, which is not in Mathlib. -/
theorem upper_bound (h : Upper.StrongRoth) : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 2 ≤ k → ∀ n : ℕ, (maxSize n k : ℝ) ≤ n + Real.exp (C * Real.log k ^ 9) := by
  obtain ⟨C, hC, H⟩ := Upper.upper h
  exact ⟨C, hC, fun k hk n => by rw [maxSize_eq_T (by omega)]; exact H k hk n⟩

end MainResults
end IsoStrip
