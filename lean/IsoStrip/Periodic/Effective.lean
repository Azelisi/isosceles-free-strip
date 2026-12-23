import IsoStrip.Periodic.Families
import Mathlib.Computability.Primrec.List
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Computability (Paper B, Theorem 15)

* `T Iso n k` is a primitive recursive function of `(n, k)`;
* there are primitive recursive functions `N0`, `P0` of `k` such that `T (n + P0 k) k = T n k + P0 k` for all `n ≥ N0 k`;
* hence the largest excess that occurs for arbitrarily large `n` is a primitive recursive function of `k`.
-/

open Finset

namespace IsoStrip
namespace Effective

open Periodic Blocks Back

section prim

variable {α : Type*} [Primcodable α] {f g h : α → ℕ}

lemma pAdd (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a + g a := Primrec.nat_add.comp hf hg
lemma pSub (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a - g a := Primrec.nat_sub.comp hf hg
lemma pMul (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a * g a := Primrec.nat_mul.comp hf hg
lemma pDiv (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a / g a := Primrec.nat_div.comp hf hg
lemma pMod (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a % g a := Primrec.nat_mod.comp hf hg
lemma pPow (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a ^ g a :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp hf hg
lemma pC (n : ℕ) : Primrec fun _ : α => n := Primrec.const n

lemma pFact : Primrec Nat.factorial := by
  have : Primrec₂ fun (n : ℕ) (y : ℕ) => (n + 1) * y := pMul (pAdd Primrec.fst (pC 1)) Primrec.snd
  refine (Primrec.nat_rec₁ 1 this).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ← ih]

lemma pForall {R : ℕ → α → Prop} (hf : Primrec f) (hR : PrimrecPred fun p : ℕ × α => R p.1 p.2) :
    PrimrecPred fun a => ∀ x < f a, R x a :=
  ((PrimrecRel.forall_mem_list (R := R) hR).comp (Primrec.list_range.comp hf) Primrec.id).of_eq (by simp)

lemma pExists {R : ℕ → α → Prop} (hf : Primrec f) (hR : PrimrecPred fun p : ℕ × α => R p.1 p.2) :
    PrimrecPred fun a => ∃ x < f a, R x a :=
  ((PrimrecRel.exists_mem_list (R := R) hR).comp (Primrec.list_range.comp hf) Primrec.id).of_eq (by simp)

lemma pEq (hf : Primrec f) (hg : Primrec g) : PrimrecPred fun a => f a = g a := Primrec.eq.comp hf hg

lemma pSum {F : α → ℕ → ℕ} (hf : Primrec f) (hF : Primrec₂ F) : Primrec fun a => ∑ i ∈ range (f a), F a i :=
  (Primrec.list_sum (Primrec.list_map (Primrec.list_range.comp hf) hF)).of_eq fun _ => rfl

end prim

/-! ### The values -/

/-- Squared distance with natural numbers. -/
def nd (a b c d : ℕ) : ℕ := ((a - c) + (c - a)) ^ 2 + ((b - d) + (d - b)) ^ 2

/-- Being an isosceles triangle, for points with natural coordinates. -/
def nIso (a b c d e f : ℕ) : Prop :=
  ¬ (c * f + d * a + b * e = c * b + a * f + d * e) ∧
    (nd a b c d = nd a b e f ∨ nd c d a b = nd c d e f ∨ nd e f a b = nd e f c d)

lemma nd_eq (a b c d : ℕ) : (nd a b c d : ℤ) = d2 ((a : ℤ), (b : ℤ)) (c, d) := by
  have h : ∀ x y : ℕ, (((x - y + (y - x)) ^ 2 : ℕ) : ℤ) = ((x : ℤ) - y) ^ 2 := by
    intro x y
    rcases le_total x y with h | h
    · rw [Nat.sub_eq_zero_of_le h, zero_add]; push_cast [Nat.cast_sub h]; ring
    · rw [Nat.sub_eq_zero_of_le h, add_zero]; push_cast [Nat.cast_sub h]; ring
  unfold nd d2
  rw [Nat.cast_add, h, h]

lemma nIso_iff (a b c d e f : ℕ) : nIso a b c d e f ↔ IsIso ((a : ℤ), (b : ℤ)) (c, d) (e, f) := by
  unfold nIso IsIso
  refine and_congr (not_congr ?_) ?_
  · have : cross ((a : ℤ), (b : ℤ)) (c, d) (e, f) = ((c * f + d * a + b * e : ℕ) : ℤ) - ((c * b + a * f + d * e : ℕ) : ℤ) := by
      simp only [cross]; push_cast; ring
    rw [this, sub_eq_zero, Nat.cast_inj]
  · simp only [← nd_eq, Nat.cast_inj]

/-- The set with mask `m` in the strip with `k` rows and `N` cells has no isosceles triangle. -/
def good (m N k : ℕ) : Prop := ∀ i < N, ∀ j < N, ∀ l < N, m / 2 ^ i % 2 = 1 → m / 2 ^ j % 2 = 1 → m / 2 ^ l % 2 = 1 →
  ¬ nIso (i / k) (i % k) (j / k) (j % k) (l / k) (l % k)

def cnt (m N : ℕ) : ℕ := ∑ i ∈ range N, m / 2 ^ i % 2

/-- There is an isosceles-free set with `c` points. -/
def Has (n k c : ℕ) : Prop := ∃ m < 2 ^ (n * k), cnt m (n * k) = c ∧ good m (n * k) k

lemma nd_prim {α : Type*} [Primcodable α] {a b c d : α → ℕ} (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) (hd : Primrec d) :
    Primrec fun x => nd (a x) (b x) (c x) (d x) :=
  pAdd (pPow (pAdd (pSub ha hc) (pSub hc ha)) (pC 2)) (pPow (pAdd (pSub hb hd) (pSub hd hb)) (pC 2))

lemma nIso_prim {α : Type*} [Primcodable α] {a b c d e f : α → ℕ} (ha : Primrec a) (hb : Primrec b) (hc : Primrec c)
    (hd : Primrec d) (he : Primrec e) (hf : Primrec f) : PrimrecPred fun x => nIso (a x) (b x) (c x) (d x) (e x) (f x) :=
  (pEq (pAdd (pAdd (pMul hc hf) (pMul hd ha)) (pMul hb he)) (pAdd (pAdd (pMul hc hb) (pMul ha hf)) (pMul hd he))).not.and
    ((pEq (nd_prim ha hb hc hd) (nd_prim ha hb he hf)).or
      ((pEq (nd_prim hc hd ha hb) (nd_prim hc hd he hf)).or (pEq (nd_prim he hf ha hb) (nd_prim he hf hc hd))))

lemma pImp {α : Type*} [Primcodable α] {p q : α → Prop} (hp : PrimrecPred p) (hq : PrimrecPred q) : PrimrecPred fun a => p a → q a := by
  classical
  exact (hp.not.or hq).of_eq fun a => imp_iff_not_or.symm

lemma good_prim {α : Type*} [Primcodable α] {m N k : α → ℕ} (hm : Primrec m) (hN : Primrec N) (hk : Primrec k) :
    PrimrecPred fun x => good (m x) (N x) (k x) := by
  unfold good
  have b : ∀ {β : Type _} [Primcodable β] {m i : β → ℕ}, Primrec m → Primrec i → PrimrecPred fun x => m x / 2 ^ i x % 2 = 1 :=
    fun hm hi => pEq (pMod (pDiv hm (pPow (pC 2) hi)) (pC 2)) (pC 1)
  refine pForall hN (pForall (hN.comp Primrec.snd) (pForall (hN.comp (Primrec.snd.comp Primrec.snd)) ?_))
  have hl : Primrec fun p : ℕ × ℕ × ℕ × α => p.1 := Primrec.fst
  have hj : Primrec fun p : ℕ × ℕ × ℕ × α => p.2.1 := Primrec.fst.comp Primrec.snd
  have hi : Primrec fun p : ℕ × ℕ × ℕ × α => p.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hx : Primrec fun p : ℕ × ℕ × ℕ × α => p.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hk' := hk.comp hx
  have hm' := hm.comp hx
  exact pImp (b hm' hi) (pImp (b hm' hj) (pImp (b hm' hl)
    (nIso_prim (pDiv hi hk') (pMod hi hk') (pDiv hj hk') (pMod hj hk') (pDiv hl hk') (pMod hl hk')).not))

lemma has_prim : PrimrecPred fun x : (ℕ × ℕ) × ℕ => Has x.1.1 x.1.2 x.2 := by
  unfold Has
  have hn : Primrec fun p : (ℕ × ℕ) × ℕ => p.1.1 := Primrec.fst.comp Primrec.fst
  have hk : Primrec fun p : (ℕ × ℕ) × ℕ => p.1.2 := Primrec.snd.comp Primrec.fst
  refine pExists (pPow (pC 2) (pMul hn hk)) ?_
  have hN := (pMul hn hk).comp (Primrec.snd (α := ℕ))
  refine PrimrecPred.and (pEq (pSum hN ?_) (Primrec.snd.comp Primrec.snd)) (good_prim Primrec.fst hN (hk.comp Primrec.snd))
  exact pMod (pDiv (Primrec.fst.comp Primrec.fst) (pPow (pC 2) Primrec.snd)) (pC 2)

/-- The point of the cell `i`. -/
def pt (k i : ℕ) : Pt := (((i / k : ℕ) : ℤ) + 1, ((i % k : ℕ) : ℤ))

lemma pt_inj {k : ℕ} : Function.Injective (pt k) := by
  intro i j h
  have h1 : i / k = j / k := by have := (Prod.mk.inj h).1; omega
  have h2 : i % k = j % k := by have := (Prod.mk.inj h).2; exact_mod_cast this
  rw [← Nat.div_add_mod i k, ← Nat.div_add_mod j k, h1, h2]

lemma pt_mem {n k : ℕ} {P : Pt} : InStrip n k P ↔ ∃ i < n * k, pt k i = P := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [InStrip, mul_zero]
    exact ⟨fun h => by omega, fun ⟨i, hi, _⟩ => by omega⟩
  constructor
  · intro h
    simp only [InStrip] at h
    obtain ⟨x, hx⟩ : ∃ x : ℕ, (x : ℤ) = P.1 - 1 := ⟨(P.1 - 1).toNat, by omega⟩
    obtain ⟨y, hy⟩ : ∃ y : ℕ, (y : ℤ) = P.2 := ⟨P.2.toNat, by omega⟩
    have hyk : y < k := by omega
    refine ⟨y + k * x, ?_, ?_⟩
    · have : (x + 1) * k ≤ n * k := Nat.mul_le_mul_right _ (by omega)
      nlinarith
    · have e1 : (y + k * x) / k = x := by rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hyk, zero_add]
      have e2 : (y + k * x) % k = y := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hyk]
      unfold pt; rw [e1, e2]
      exact Prod.ext (by dsimp only; omega) hy
  · rintro ⟨i, hi, rfl⟩
    have h1 : i / k < n := (Nat.div_lt_iff_lt_mul (by omega)).2 hi
    have h2 := Nat.mod_lt i (show 0 < k by omega)
    obtain ⟨x, hx⟩ : ∃ x, i / k = x := ⟨_, rfl⟩
    simp only [InStrip, pt]
    rw [hx] at h1 ⊢; omega

/-- The set of points with mask `m`. -/
def cells (m n k : ℕ) : Finset Pt := ((range (n * k)).filter fun i => m / 2 ^ i % 2 = 1).image (pt k)

lemma pt_cells {m n k i : ℕ} : pt k i ∈ cells m n k ↔ i < n * k ∧ m / 2 ^ i % 2 = 1 := by
  rw [cells, mem_image]
  constructor
  · rintro ⟨j, hj, h⟩
    rw [pt_inj h] at hj; simpa using hj
  · intro h; exact ⟨i, by simpa using h, rfl⟩

lemma cells_strip {m n k : ℕ} : ∀ P ∈ cells m n k, InStrip n k P := by
  intro P hP
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hP
  exact pt_mem.2 ⟨i, mem_range.1 (mem_filter.1 hi).1, rfl⟩

lemma card_cells (m n k : ℕ) : #(cells m n k) = cnt m (n * k) := by
  rw [cells, card_image_of_injective _ pt_inj, card_filter]
  refine sum_congr rfl fun i _ => ?_
  have := Nat.mod_two_eq_zero_or_one (m / 2 ^ i)
  split_ifs <;> omega

lemma exists_mask {n k : ℕ} {S : Finset Pt} (h : ∀ P ∈ S, InStrip n k P) : ∃ m < 2 ^ (n * k), cells m n k = S := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, Nat.ofBits (fun i : Fin (n * k) => decide (pt k i ∈ S)) = m := ⟨_, rfl⟩
  have bit : ∀ i < n * k, m / 2 ^ i % 2 = 1 ↔ pt k i ∈ S := by
    intro i hi
    have := Nat.testBit_ofBits_lt (fun i : Fin (n * k) => decide (pt k i ∈ S)) i hi
    rw [hm, Nat.testBit_eq_decide_div_mod_eq] at this
    simpa using this
  refine ⟨m, hm ▸ Nat.ofBits_lt_two_pow _, ?_⟩
  ext P
  constructor
  · intro hP
    obtain ⟨i, hi, rfl⟩ := pt_mem.1 (cells_strip P hP)
    exact (bit i hi).1 (pt_cells.1 hP).2
  · intro hP
    obtain ⟨i, hi, rfl⟩ := pt_mem.1 (h P hP)
    exact pt_cells.2 ⟨hi, (bit i hi).2 hP⟩

lemma iso_pt (k i j l : ℕ) : nIso (i / k) (i % k) (j / k) (j % k) (l / k) (l % k) ↔ IsIso (pt k i) (pt k j) (pt k l) := by
  rw [nIso_iff, ← isIso_translate _ _ _ (1, 0)]
  simp [pt]

lemma has_iff {n k : ℕ} (c : ℕ) :
    Has n k c ↔ ∃ S : Finset Pt, (∀ P ∈ S, InStrip n k P) ∧ IsoFree (S : Set Pt) ∧ #S = c := by
  have key : ∀ m, good m (n * k) k ↔ IsoFree (cells m n k : Set Pt) := by
    intro m
    constructor
    · intro hg A hA B hB C hC
      obtain ⟨i, -, rfl⟩ := pt_mem.1 (cells_strip A (mem_coe.1 hA))
      obtain ⟨j, -, rfl⟩ := pt_mem.1 (cells_strip B (mem_coe.1 hB))
      obtain ⟨l, -, rfl⟩ := pt_mem.1 (cells_strip C (mem_coe.1 hC))
      rw [mem_coe, pt_cells] at hA hB hC
      rw [← iso_pt]
      exact hg i hA.1 j hB.1 l hC.1 hA.2 hB.2 hC.2
    · intro h i hi j hj l hl a b c
      rw [iso_pt]
      exact h _ (mem_coe.2 (pt_cells.2 ⟨hi, a⟩)) _ (mem_coe.2 (pt_cells.2 ⟨hj, b⟩)) _ (mem_coe.2 (pt_cells.2 ⟨hl, c⟩))
  constructor
  · rintro ⟨m, -, hc, hg⟩
    exact ⟨cells m n k, cells_strip, (key m).1 hg, (card_cells m n k).trans hc⟩
  · rintro ⟨S, h1, h2, h3⟩
    obtain ⟨m, hm, rfl⟩ := exists_mask h1
    exact ⟨m, hm, (card_cells m n k).symm.trans h3, (key m).2 h2⟩

/-- `T(n,k)` is a primitive recursive function of `(n,k)`. -/
theorem T_primrec : Primrec₂ fun n k => T Iso n k := by
  classical
  have h : Primrec fun x : ℕ × ℕ => Nat.findGreatest (fun c => Has x.1 x.2 c) (x.1 * x.2) :=
    Primrec.nat_findGreatest (pMul Primrec.fst Primrec.snd) has_prim
  refine h.of_eq fun ⟨n, k⟩ => ?_
  dsimp only
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [mul_zero, Nat.findGreatest_zero]
    refine (Nat.le_zero.1 (Finset.sup_le fun S hS => ?_)).symm
    rw [mem_filter, mem_powerset, Nat.cast_zero, Ico_self, product_empty, subset_empty] at hS
    rw [hS.1]; rfl
  obtain ⟨⟨S, h1, h2, h3⟩, h4⟩ := T_iso_spec hk n
  apply le_antisymm
  · have h0 : Has n k 0 := (has_iff 0).2 ⟨∅, by simp, by intro A hA; simp at hA, rfl⟩
    obtain ⟨S', a, b, c⟩ := (has_iff _).1 (Nat.findGreatest_spec (P := fun c => Has n k c) (Nat.zero_le (n * k)) h0)
    rw [← c]; exact h4 S' a b
  · refine Nat.le_findGreatest ?_ ((has_iff _).2 ⟨S, h1, h2, h3⟩)
    rw [← h3]
    have := card_le_card (mem_strip.2 h1)
    rw [card_product, Int.card_Icc, Int.card_Ico] at this
    simpa using this

/-! ### An explicit bound in the corners theorem -/

def Mb (K : ℕ) : ℕ := 9 * (8 * K ^ 4)
def Ib (M : ℕ) : ℕ := 100 * (8 * M) ^ 5 + 4 * M + 8
def Sb (M : ℕ) : ℕ := SzemerediRegularity.stepBound^[4 * (8 * M) ^ 5] (Ib M)
def Rb (M : ℕ) : ℕ := Sb M * 16 ^ Sb M
def Cb (K : ℕ) : ℕ := 2 * (16 * Mb K * Rb (Mb K)) ^ 3 + 2

lemma bound_le {M : ℕ} (hM : 1 ≤ M) : SzemerediRegularity.bound (1 / (M : ℝ) / 8) (4 * M) ≤ Rb M := by
  have M0 : (0 : ℝ) < M := by exact_mod_cast hM
  have e1 : ((1 / (M : ℝ) / 8) ^ 5) = 1 / (8 * M) ^ 5 := by field_simp
  have e2 : ⌊4 / (1 / (M : ℝ) / 8) ^ 5⌋₊ = 4 * (8 * M) ^ 5 := by
    rw [e1, div_div_eq_mul_div, div_one]
    exact_mod_cast Nat.floor_natCast (R := ℝ) (4 * (8 * M) ^ 5)
  have hI : SzemerediRegularity.initialBound (1 / (M : ℝ) / 8) (4 * M) ≤ Ib M := by
    unfold SzemerediRegularity.initialBound Ib
    have : ⌊Real.log (100 / (1 / (M : ℝ) / 8) ^ 5) / Real.log 4⌋₊ ≤ 100 * (8 * M) ^ 5 := by
      apply Nat.floor_le_of_le
      rw [e1, div_div_eq_mul_div, div_one]
      have x1 : (1 : ℝ) ≤ 100 * (8 * M) ^ 5 := by
        have : (1 : ℝ) ≤ M := by exact_mod_cast hM
        have : (1 : ℝ) ≤ (8 * M) ^ 5 := one_le_pow₀ (by linarith)
        linarith
      have l4 : 1 ≤ Real.log 4 := by
        rw [Real.le_log_iff_exp_le (by norm_num)]
        linarith [Real.exp_one_lt_d9]
      have := Real.log_le_self (show (0 : ℝ) ≤ 100 * (8 * M) ^ 5 by positivity)
      push_cast
      exact (div_le_self (Real.log_nonneg x1) l4).trans this
    omega
  unfold SzemerediRegularity.bound Rb
  rw [e2]
  have : SzemerediRegularity.stepBound^[4 * (8 * M) ^ 5] (SzemerediRegularity.initialBound (1 / (M : ℝ) / 8) (4 * M)) ≤ Sb M :=
    SzemerediRegularity.stepBound_mono.iterate _ hI
  exact Nat.mul_le_mul this (Nat.pow_le_pow_right (by norm_num) this)

lemma corners_le {K : ℕ} (hK : 1 ≤ K) : max 1 (cornersTheoremBound ((1 : ℝ) / (8 * K ^ 4))) ≤ Cb K := by
  obtain ⟨M, hM⟩ : ∃ M, Mb K = M := ⟨_, rfl⟩
  have M1 : 1 ≤ M := by rw [← hM]; unfold Mb; have := Nat.one_le_pow 4 K hK; omega
  have M0 : (1 : ℝ) ≤ M := by exact_mod_cast M1
  have e : (1 : ℝ) / (8 * K ^ 4) / 9 = 1 / M := by
    rw [← hM]; unfold Mb; push_cast; rw [div_div]; ring_nf
  have ce : ⌈4 / (1 / (M : ℝ))⌉₊ = 4 * M := by
    rw [div_div_eq_mul_div, div_one]
    exact_mod_cast Nat.ceil_natCast (R := ℝ) (4 * M)
  obtain ⟨b, hb⟩ : ∃ b, SzemerediRegularity.bound (1 / (M : ℝ) / 8) (4 * M) = b := ⟨_, rfl⟩
  have b1 : 1 ≤ b := by rw [← hb]; exact SzemerediRegularity.bound_pos _ _
  have bR : b ≤ Rb M := by rw [← hb]; exact bound_le M1
  have b1' : (1 : ℝ) ≤ b := by exact_mod_cast b1
  have bR' : (b : ℝ) ≤ Rb M := by exact_mod_cast bR
  obtain ⟨W, hW⟩ : ∃ W : ℝ, 16 * (M : ℝ) * Rb M = W := ⟨_, rfl⟩
  have W0 : 16 * (M : ℝ) * b ≤ W := by rw [← hW]; exact mul_le_mul_of_nonneg_left bR' (by positivity)
  have W1 : 16 * (M : ℝ) ≤ W := le_trans (by nlinarith) W0
  have Wp : 0 < W := by linarith
  have low : (2 * W ^ 3)⁻¹ ≤ SimpleGraph.triangleRemovalBound (1 / (M : ℝ)) := by
    unfold SimpleGraph.triangleRemovalBound
    rw [ce, hb]
    refine le_min ?_ ?_
    · push_cast
      apply inv_anti₀ (by positivity)
      have : (4 * (M : ℝ)) ^ 3 ≤ W ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
      linarith
    · have h1 : (1 / 2 : ℝ) ≤ 1 - min 1 (1 / (M : ℝ)) / 4 := by
        have := min_le_left 1 (1 / (M : ℝ)); linarith
      have h2 : W⁻¹ ≤ 1 / (M : ℝ) / (16 * b) := by
        rw [div_div, one_div]
        exact inv_anti₀ (by positivity) (by linarith)
      have h3 : W⁻¹ ^ 3 ≤ (1 / (M : ℝ) / (16 * b)) ^ 3 := pow_le_pow_left₀ (by positivity) h2 3
      calc (2 * W ^ 3)⁻¹ = 1 / 2 * W⁻¹ ^ 3 := by rw [mul_inv, inv_pow]; ring
        _ ≤ _ := mul_le_mul h1 h3 (by positivity) (by linarith)
  have fin : cornersTheoremBound ((1 : ℝ) / (8 * K ^ 4)) ≤ 2 * (16 * M * Rb M) ^ 3 + 1 := by
    unfold cornersTheoremBound
    rw [e]
    refine Nat.succ_le_succ (Nat.floor_le_of_le ?_)
    have p : (0 : ℝ) < (2 * W ^ 3)⁻¹ := by positivity
    calc (SimpleGraph.triangleRemovalBound (1 / (M : ℝ)) * 27)⁻¹ ≤ ((2 * W ^ 3)⁻¹)⁻¹ := inv_anti₀ p (by linarith)
      _ = 2 * W ^ 3 := inv_inv _
      _ = ((2 * (16 * M * Rb M) ^ 3 : ℕ) : ℝ) := by subst hW; push_cast; rfl
  unfold Cb
  rw [hM]
  omega

lemma doubling_Cb {K : ℕ} (hK : 1 ≤ K) : Doubling K (Cb K) :=
  fun Z hZ hC => large_doubling_corners K Z hZ ((corners_le hK).trans hC)

/-! ### Primitive recursive threshold and period -/

section
open Primrec

lemma Mb_prim : Primrec Mb := pMul (pC 9) (pMul (pC 8) (pPow .id (pC 4)))

lemma Ib_prim : Primrec Ib := pAdd (pAdd (pMul (pC 100) (pPow (pMul (pC 8) .id) (pC 5))) (pMul (pC 4) .id)) (pC 8)

lemma Sb_prim : Primrec Sb :=
  Primrec.nat_iterate (pMul (pC 4) (pPow (pMul (pC 8) .id) (pC 5))) Ib_prim
    (h := fun _ n => SzemerediRegularity.stepBound n) (pMul Primrec.snd (pPow (pC 4) Primrec.snd))

lemma Rb_prim : Primrec Rb := pMul Sb_prim (pPow (pC 16) Sb_prim)

lemma Cb_prim : Primrec Cb :=
  pAdd (pMul (pC 2) (pPow (pMul (pMul (pC 16) Mb_prim) (Rb_prim.comp Mb_prim)) (pC 3))) (pC 2)

lemma up_prim : Primrec up := by
  have h1 : Primrec fun q : ℕ × ℕ × ℕ => q.1 := Primrec.fst
  have h2 : Primrec fun q : ℕ × ℕ × ℕ => q.2.1 := Primrec.fst.comp Primrec.snd
  have h3 : Primrec fun q : ℕ × ℕ × ℕ => q.2.2 := Primrec.snd.comp Primrec.snd
  have hf := pFact.comp h1
  exact (pMul (pC 2) (pMul hf h1)).pair
    ((pAdd (pMul (pC 2) (pAdd (pMul hf h2) (pC 1))) (pMul hf h3)).pair (pMul hf h3))

lemma sc_prim : Primrec₂ sc := by
  have : Primrec₂ fun (k : ℕ) (p : ℕ × ℕ) => k * p.2.factorial + p.2 :=
    pAdd (pMul Primrec.fst (pFact.comp (Primrec.snd.comp Primrec.snd))) (Primrec.snd.comp Primrec.snd)
  refine (Primrec.nat_rec (Primrec.const 1) this).of_eq fun k t => ?_
  dsimp only
  induction t with
  | zero => rfl
  | succ t ih => simp only [sc]; rw [← ih]

lemma per_prim : Primrec per :=
  pMul (pAdd (pMul (pC 2) .id) (pC 1)) (pFact.comp (sc_prim.comp .id .id))

/-- The constant `C0` for `k` rows. -/
def Ck (k : ℕ) : ℕ := Cb (2 * (k * k) + 1)

lemma Ck_prim : Primrec Ck := Cb_prim.comp (pAdd (pMul (pC 2) (pMul .id .id)) (pC 1))

lemma par_prim : Primrec fun x : (ℕ × ℕ) × ℕ × ℕ × ℕ => par x.1.1 (Ck x.1.1) x.1.2 x.2 := by
  have k : Primrec fun x : (ℕ × ℕ) × ℕ × ℕ × ℕ => x.1.1 := Primrec.fst.comp Primrec.fst
  have s : Primrec fun x : (ℕ × ℕ) × ℕ × ℕ × ℕ => x.1.2 := Primrec.snd.comp Primrec.fst
  have q1 : Primrec fun x : (ℕ × ℕ) × ℕ × ℕ × ℕ => x.2.1 := Primrec.fst.comp Primrec.snd
  have q2 : Primrec fun x : (ℕ × ℕ) × ℕ × ℕ × ℕ => x.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have q3 : Primrec fun x : (ℕ × ℕ) × ℕ × ℕ × ℕ => x.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hnum : Primrec fun x : (ℕ × ℕ) × ℕ × ℕ × ℕ => num x.1.1 (Ck x.1.1) + 1 := by
    unfold num
    have a := pMul (pMul (pC 4) (pMul k k)) (Ck_prim.comp k)
    exact pAdd (pAdd (pMul (pC 2) (pAdd a (pMul (pMul (pC 2) k) (pAdd a (pC 1))))) (pC 1)) (pC 1)
  have hq : Primrec fun x : (ℕ × ℕ) × ℕ × ℕ × ℕ => ((x.2.1 + 1, x.2.2.1 + 1, per x.1.1 * x.2.2.2) : ℕ × ℕ × ℕ) :=
    (pAdd q1 (pC 1)).pair ((pAdd q2 (pC 1)).pair (pMul (per_prim.comp k) q3))
  have hup : Primrec₂ fun (_ : (ℕ × ℕ) × ℕ × ℕ × ℕ) (q : ℕ × ℕ × ℕ) => up q := up_prim.comp Primrec.snd
  exact Primrec.nat_iterate hnum (Primrec.nat_iterate (pAdd s (pC 1)) hq hup) hup

/-- Threshold and period for `k` rows. -/
def pk (k : ℕ) : ℕ × ℕ × ℕ := par k (Ck k) 3 (rq 1 k)

lemma pk_prim : Primrec pk := by
  have hq : Primrec fun k => rq 1 k := by
    unfold rq
    exact (pAdd (pMul (pC 2) .id) (pC 4)).pair ((pAdd (pMul (pC 1) (pMul .id .id)) (pC 1)).pair (pC 1))
  have h := par_prim.comp ((Primrec.id.pair (pC 3)).pair hq)
  dsimp only [id] at h
  unfold pk
  exact h

def N0 (k : ℕ) : ℕ := (pk k).2.1 + 1
def P0 (k : ℕ) : ℕ := (pk k).2.2

lemma N0_prim : Primrec N0 := pAdd (Primrec.fst.comp (Primrec.snd.comp pk_prim)) (pC 1)
lemma P0_prim : Primrec P0 := Primrec.snd.comp (Primrec.snd.comp pk_prim)

end

lemma P0_pos (k : ℕ) : 1 ≤ P0 k := par_pos le_rfl

lemma T_bounds {k : ℕ} (hk : 1 ≤ k) (n : ℕ) : n ≤ T Iso n k ∧ T Iso n k ≤ n + 2 * (k * k) * Ck k := by
  rw [T_iso]; exact T_le (doubling_Cb (by omega)) (rect_alpha 1 k) (rect_row 1 hk) n

lemma T_period {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hn : N0 k ≤ n) : T Iso (n + P0 k) k = T Iso n k + P0 k := by
  rw [T_iso, T_iso]
  exact periodic (doubling_Cb (by omega)) le_rfl (rect_alpha 1 k) (rect_row 1 hk) (rect_stable zero_le_one (by simp) k) hn

/-- **Computability** (Paper B, Theorem 15). Threshold, period and values are given by primitive recursive functions. -/
theorem effective : Primrec₂ (fun n k => T Iso n k) ∧ ∃ N P : ℕ → ℕ, Primrec N ∧ Primrec P ∧
    ∀ k, 1 ≤ k → 1 ≤ P k ∧ ∀ n, N k ≤ n → T Iso (n + P k) k = T Iso n k + P k :=
  ⟨T_primrec, N0, P0, N0_prim, P0_prim, fun k hk => ⟨P0_pos k, fun _ hn => T_period hk hn⟩⟩

/-- The limiting excess of a function with bounded and eventually periodic excess. -/
lemma limit_excess {t : ℕ → ℕ} {N P C : ℕ} (hP : 1 ≤ P) (hb : ∀ n, n ≤ t n ∧ t n ≤ n + C) (hp : ∀ n, N ≤ n → t (n + P) = t n + P)
    [DecidablePred fun c => ∃ i < P, t (N + i) = N + i + c] :
    (∃ n0, ∀ n, n0 ≤ n → t n ≤ n + Nat.findGreatest (fun c => ∃ i < P, t (N + i) = N + i + c) C) ∧
    ∀ m, ∃ n, m ≤ n ∧ t n = n + Nat.findGreatest (fun c => ∃ i < P, t (N + i) = N + i + c) C := by
  have shift : ∀ j i, t (N + i + j * P) = t (N + i) + j * P := by
    intro j i
    induction j with
    | zero => simp
    | succ j ih =>
      have e : N + i + (j + 1) * P = N + i + j * P + P := by ring
      rw [e, hp _ (by omega), ih]; ring
  refine ⟨⟨N, fun n hn => ?_⟩, fun m => ?_⟩
  · obtain ⟨i, j, hi, hj⟩ : ∃ i j, i < P ∧ n = N + i + j * P :=
      ⟨(n - N) % P, (n - N) / P, Nat.mod_lt _ hP, by
        have := Nat.mod_add_div (n - N) P; rw [mul_comm ((n - N) / P)]; omega⟩
    have b := hb (N + i)
    have := Nat.le_findGreatest (P := fun c => ∃ i < P, t (N + i) = N + i + c) (n := C) (m := t (N + i) - (N + i)) (by omega)
      ⟨i, hi, by omega⟩
    rw [hj, shift]; omega
  · have b := hb (N + 0)
    obtain ⟨i, _, hi⟩ := Nat.findGreatest_spec (P := fun c => ∃ i < P, t (N + i) = N + i + c) (n := C)
      (m := t (N + 0) - (N + 0)) (by omega) ⟨0, by omega, by omega⟩
    refine ⟨N + i + m * P, by nlinarith, ?_⟩
    rw [shift, hi]; ring

/-- **The limiting excess is computable**: there is a primitive recursive `e` such that, for every `k ≥ 1`, `T(n,k) - n ≤ e k` for
all large `n`, with equality for arbitrarily large `n`. -/
theorem excess_computable : ∃ e : ℕ → ℕ, Primrec e ∧ ∀ k, 1 ≤ k →
    (∃ n0, ∀ n, n0 ≤ n → T Iso n k ≤ n + e k) ∧ ∀ m, ∃ n, m ≤ n ∧ T Iso n k = n + e k := by
  classical
  let R : ℕ → ℕ → Prop := fun k c => ∃ i < P0 k, T Iso (N0 k + i) k = N0 k + i + c
  have hR : PrimrecRel R := by
    refine pExists (P0_prim.comp Primrec.fst) ?_
    have hk : Primrec fun p : ℕ × ℕ × ℕ => p.2.1 := Primrec.fst.comp Primrec.snd
    have hn : Primrec fun p : ℕ × ℕ × ℕ => N0 p.2.1 + p.1 := pAdd (N0_prim.comp hk) Primrec.fst
    exact pEq (T_primrec.comp hn hk) (pAdd hn (Primrec.snd.comp Primrec.snd))
  refine ⟨fun k => Nat.findGreatest (R k) (2 * (k * k) * Ck k), Primrec.nat_findGreatest (pMul (pMul (pC 2) (pMul .id .id)) Ck_prim) hR,
    fun k hk => ?_⟩
  have hper : ∀ n, N0 k ≤ n → T Iso (n + P0 k) k = T Iso n k + P0 k := fun n hn => T_period hk hn
  have hb := T_bounds hk
  have hP := P0_pos k
  simp only [R]
  generalize 2 * (k * k) * Ck k = C at hb ⊢
  generalize N0 k = N at hper ⊢
  generalize P0 k = P at hper hP ⊢
  exact limit_excess (t := fun n => T Iso n k) hP hb hper

end Effective
end IsoStrip
