import IsoStrip.Four.TightData
import IsoStrip.Triangles.Types

/-!
# Four rows: `T(n,4) ≤ n + 2` for `n ≥ 2`, assuming the certificate

`skey S x` is the key of the state of `S` after column `x`. Following the certificate from state `0`
along the columns of an isosceles-free `S` gives states `idx S j` with `key (idx S j) = skey S j`
and `∑ |c| + φ ≤ 3 + j`, so `#S ≤ n + 3`. If `#S = n + 3`, every step is tight and the patterns of
`TightData.lean` exclude potential `0` at the end.
-/

namespace IsoStrip
namespace Four

def pop (m : ℕ) : ℕ := ((Finset.range 4).filter (fun y => m.testBit y)).card

lemma popK_eq (m : ℕ) : popK m = pop m := by
  have e : Finset.range 4 = {0, 1, 2, 3} := by decide
  simp only [popK, pop, e, Finset.filter_insert, Finset.filter_singleton]
  by_cases h0 : m.testBit 0 <;> by_cases h1 : m.testBit 1 <;> by_cases h2 : m.testBit 2 <;>
    by_cases h3 : m.testBit 3 <;> simp [h0, h1, h2, h3]

section
variable (S : Finset Pt)

def colMask (x : ℤ) : ℕ :=
  (if (x, 0) ∈ S then 1 else 0) + (if (x, 1) ∈ S then 2 else 0) + (if (x, 2) ∈ S then 4 else 0) +
    (if (x, 3) ∈ S then 8 else 0)

lemma colMask_lt (x : ℤ) : colMask S x < 16 := by
  unfold colMask; split_ifs <;> norm_num

lemma testBit_colMask (x : ℤ) {y : ℕ} (hy : y < 4) :
    (colMask S x).testBit y = true ↔ (x, (y : ℤ)) ∈ S := by
  unfold colMask
  interval_cases y <;> by_cases h0 : ((x, 0) : Pt) ∈ S <;> by_cases h1 : ((x, 1) : Pt) ∈ S <;>
    by_cases h2 : ((x, 2) : Pt) ∈ S <;> by_cases h3 : ((x, 3) : Pt) ∈ S <;> simp [h0, h1, h2, h3] <;> decide

lemma testBit_colMask' (x : ℤ) {y : ℕ} (hy : y < 4) :
    (colMask S x).testBit y = decide ((x, (y : ℤ)) ∈ S) := by
  rw [Bool.eq_iff_iff, testBit_colMask S x hy, decide_eq_true_iff]

/-- The column features recorded by the flags. -/
def cprop (j : ℕ) (x : ℤ) : Prop :=
  match j with
  | 0 => (x, 1) ∈ S
  | 1 => (x, 0) ∈ S ∧ (x, 2) ∈ S
  | 2 => (x, 2) ∈ S
  | _ => (x, 1) ∈ S ∧ (x, 3) ∈ S

open Classical in
noncomputable def fl (j : ℕ) (x : ℤ) : ℕ := if ∃ x' ≤ x - 6, cprop S j x' then 1 else 0

lemma fl_le (j : ℕ) (x : ℤ) : fl S j x ≤ 1 := by unfold fl; split_ifs <;> norm_num

open Classical in
lemma fl_succ (j : ℕ) (x : ℤ) :
    fl S j (x + 1) = max (fl S j x) (if cprop S j (x - 5) then 1 else 0) := by
  have e : (∃ x' ≤ x + 1 - 6, cprop S j x') ↔ (∃ x' ≤ x - 6, cprop S j x') ∨ cprop S j (x - 5) := by
    constructor
    · rintro ⟨x', hx', hp⟩
      rcases (show x' ≤ x - 6 ∨ x' = x - 5 by omega) with h | rfl
      · exact Or.inl ⟨x', h, hp⟩
      · exact Or.inr hp
    · rintro (⟨x', hx', hp⟩ | hp)
      · exact ⟨x', by omega, hp⟩
      · exact ⟨x - 5, by omega, hp⟩
  unfold fl
  by_cases h1 : ∃ x' ≤ x - 6, cprop S j x' <;> by_cases h2 : cprop S j (x - 5) <;>
    simp [h1, h2, e]

open Classical in
lemma g_colMask (j : ℕ) (hj : j < 4) (x : ℤ) :
    g j (colMask S x) = if cprop S j x then 1 else 0 := by
  interval_cases j <;>
    simp [g, cprop, testBit_colMask' S x (show 0 < 4 by norm_num), testBit_colMask' S x (show 1 < 4 by norm_num),
      testBit_colMask' S x (show 2 < 4 by norm_num), testBit_colMask' S x (show 3 < 4 by norm_num)]

noncomputable def skey (x : ℤ) : ℕ :=
  colMask S (x - 5) + 16 * colMask S (x - 4) + 256 * colMask S (x - 3) + 4096 * colMask S (x - 2) +
    65536 * colMask S (x - 1) + 1048576 * colMask S x +
    16777216 * (fl S 0 x + 2 * fl S 1 x + 4 * fl S 2 x + 8 * fl S 3 x)

lemma digits_skey (x : ℤ) :
    digits (skey S x) ++ [colMask S (x + 1)] =
      [colMask S (x - 5), colMask S (x - 4), colMask S (x - 3), colMask S (x - 2), colMask S (x - 1),
        colMask S x, colMask S (x + 1)] := by
  have := colMask_lt S (x - 5); have := colMask_lt S (x - 4); have := colMask_lt S (x - 3)
  have := colMask_lt S (x - 2); have := colMask_lt S (x - 1); have := colMask_lt S x
  simp only [digits, skey, List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

lemma skey_bits (x : ℤ) :
    skey S x % 16 = colMask S (x - 5) ∧ skey S x / 2 ^ 24 % 2 = fl S 0 x ∧
      skey S x / 2 ^ 25 % 2 = fl S 1 x ∧ skey S x / 2 ^ 26 % 2 = fl S 2 x ∧
      skey S x / 2 ^ 27 % 2 = fl S 3 x := by
  have := colMask_lt S (x - 5); have := colMask_lt S (x - 4); have := colMask_lt S (x - 3)
  have := colMask_lt S (x - 2); have := colMask_lt S (x - 1); have := colMask_lt S x
  have := fl_le S 0 x; have := fl_le S 1 x; have := fl_le S 2 x; have := fl_le S 3 x
  simp only [skey, Nat.reducePow]
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

lemma next_skey (x : ℤ) : nextKey (skey S x) (colMask S (x + 1)) = skey S (x + 1) := by
  obtain ⟨h16, h0, h1, h2, h3⟩ := skey_bits S x
  have hw : skey S x % 2 ^ 24 / 16 = colMask S (x - 4) + 16 * colMask S (x - 3) +
      256 * colMask S (x - 2) + 4096 * colMask S (x - 1) + 65536 * colMask S x := by
    have := colMask_lt S (x - 5); have := colMask_lt S (x - 4); have := colMask_lt S (x - 3)
    have := colMask_lt S (x - 2); have := colMask_lt S (x - 1); have := colMask_lt S x
    simp only [skey, Nat.reducePow]; omega
  unfold nextKey
  rw [hw, h16, h0, h1, h2, h3, g_colMask S 0 (by norm_num), g_colMask S 1 (by norm_num),
    g_colMask S 2 (by norm_num), g_colMask S 3 (by norm_num)]
  simp only [skey, fl_succ, show x + 1 - 5 = x - 4 by ring, show x + 1 - 4 = x - 3 by ring,
    show x + 1 - 3 = x - 2 by ring, show x + 1 - 2 = x - 1 by ring, show x + 1 - 1 = x by ring,
    Nat.reducePow]

lemma present_mem (x : ℤ) {p : ℕ}
    (hp : present [colMask S (x - 5), colMask S (x - 4), colMask S (x - 3), colMask S (x - 2),
      colMask S (x - 1), colMask S x, colMask S (x + 1)] p = true) : ptOf p + (x - 5, 0) ∈ S := by
  unfold present at hp
  have hy : p % 4 < 4 := Nat.mod_lt _ (by norm_num)
  obtain ⟨j, hj⟩ : ∃ j, p / 4 = j := ⟨_, rfl⟩
  rw [hj] at hp
  have key : (ptOf p + (x - 5, 0) : Pt) = (x - 5 + j, ((p % 4 : ℕ) : ℤ)) := by
    simp only [ptOf, hj, Prod.mk_add_mk, add_zero, Prod.mk.injEq, and_true]; ring
  rw [key]
  rcases (show j < 7 ∨ 7 ≤ j by omega) with h | h
  · interval_cases j <;>
    · simp only [List.getD_cons_zero, List.getD_cons_succ] at hp
      have := (testBit_colMask S _ hy).1 hp
      convert this using 2; ring
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)] at hp
    simp at hp

lemma fl_pt {j : ℕ} {x : ℤ} (h : fl S j x = 1) : ∃ x' ≤ x - 6, cprop S j x' := by
  classical
  unfold fl at h; split_ifs at h with h'; exact h'

lemma vert {a z y : ℤ} (hz : z ≠ a) : IsIso (a, y) (a, y + 2) (z, y + 1) := by
  have := (isIso_translate (a, 0) (a, 2) (z, 1) (0, y)).2 (types_IV hz)
  simpa [add_comm, add_left_comm] using this

lemma vert' {a z y : ℤ} (hz : z ≠ a) : IsIso (z, y) (z, y + 2) (a, y + 1) := vert hz.symm

/-- One step of the certificate along `S`. -/
lemma cert_step (hS : IsoFree (S : Set Pt)) (hcert : ∀ i < NSTATES, ∀ c < 16, okI i c = true)
    {i : ℕ} (hi : i < NSTATES) {x : ℤ} (hk : key i = skey S x) :
    ent i (colMask S (x + 1)) % 2 = 0 ∧ ent i (colMask S (x + 1)) / 2 < NSTATES ∧
      key (ent i (colMask S (x + 1)) / 2) = skey S (x + 1) ∧
      popK (colMask S (x + 1)) + phiI (ent i (colMask S (x + 1)) / 2) ≤ phiI i + 1 := by
  set c := colMask S (x + 1) with hc
  have h := hcert i hi c (colMask_lt S _)
  unfold okI at h
  split_ifs at h with he hw
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rw [hk, hc, next_skey] at h2
    exact ⟨he, h1, h2, h3⟩
  · exfalso
    obtain ⟨_, h0, h1', h2', h3'⟩ := skey_bits S x
    have tb : ∀ y : ℕ, y < 4 → c.testBit y = true → (x + 1, (y : ℤ)) ∈ S :=
      fun y hy hb => (testBit_colMask S _ hy).1 hb
    generalize ent i c / 2 = w at h hw
    rw [hk] at h
    interval_cases w <;> simp only [flagKill, Bool.and_eq_true, beq_iff_eq] at h
    · obtain ⟨⟨hf, ha⟩, hb⟩ := h
      rw [h0] at hf
      obtain ⟨x', hx', hp⟩ := fl_pt S hf
      have := vert (a := x + 1) (z := x') (y := 0) (by omega)
      exact hS _ (tb 0 (by norm_num) ha) _ (by simpa using tb 2 (by norm_num) hb) _ (by simpa [cprop] using hp)
        (by simpa using this)
    · obtain ⟨hf, ha⟩ := h
      rw [h1'] at hf
      obtain ⟨x', hx', hp0, hp2⟩ := fl_pt S hf
      have := vert' (a := x + 1) (z := x') (y := 0) (by omega)
      exact hS _ hp0 _ (by simpa using hp2) _ (by simpa using tb 1 (by norm_num) ha) (by simpa using this)
    · obtain ⟨⟨hf, ha⟩, hb⟩ := h
      rw [h2'] at hf
      obtain ⟨x', hx', hp⟩ := fl_pt S hf
      have := vert (a := x + 1) (z := x') (y := 1) (by omega)
      exact hS _ (by simpa using tb 1 (by norm_num) ha) _ (by simpa using tb 3 (by norm_num) hb) _
        (by simpa [cprop] using hp) (by norm_num at this ⊢; exact this)
    · obtain ⟨hf, ha⟩ := h
      rw [h3'] at hf
      obtain ⟨x', hx', hp1, hp3⟩ := fl_pt S hf
      have := vert' (a := x + 1) (z := x') (y := 1) (by omega)
      exact hS _ hp1 _ (by simpa using hp3) _ (by simpa using tb 2 (by norm_num) ha)
        (by norm_num at this ⊢; exact this)
  · exfalso
    unfold triN at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨ha, hb⟩, hd⟩, hiso⟩ := h
    rw [hk, digits_skey] at ha hb hd
    exact hS _ (present_mem S x ha) _ (present_mem S x hb) _ (present_mem S x hd)
      ((isIso_translate _ _ _ _).2 ((isoN_iff _ _ _).1 hiso))

def idx : ℕ → ℕ
  | 0 => 0
  | j + 1 => ent (idx j) (colMask S ((j : ℤ) + 1)) / 2

lemma colMask_out (hstrip : ∀ P ∈ S, InStrip (n : ℤ) 4 P) {x : ℤ} (hx : x ≤ 0) : colMask S x = 0 := by
  have : ∀ y : ℤ, (x, y) ∉ S := fun y h => by have := (hstrip _ h).1; simp at this; omega
  simp [colMask, this]

variable {n : ℕ} (hstrip : ∀ P ∈ S, InStrip (n : ℤ) 4 P)
include hstrip

lemma skey_zero : skey S 0 = 0 := by
  have hf : ∀ j, fl S j 0 = 0 := by
    intro j
    classical
    unfold fl
    rw [ite_eq_right_iff.2 (fun h => absurd h ?_)]
    rintro ⟨x', hx', hp⟩
    have : ∃ y, (x', y) ∈ S := by
      unfold cprop at hp
      split at hp
      · exact ⟨_, hp⟩
      · exact ⟨_, hp.1⟩
      · exact ⟨_, hp⟩
      · exact ⟨_, hp.1⟩
    obtain ⟨y, hy⟩ := this
    have := (hstrip _ hy).1; simp at this; omega
  simp [skey, hf, colMask_out S hstrip (x := -5) (by norm_num), colMask_out S hstrip (x := -4) (by norm_num),
    colMask_out S hstrip (x := -3) (by norm_num), colMask_out S hstrip (x := -2) (by norm_num),
    colMask_out S hstrip (x := -1) (by norm_num), colMask_out S hstrip (le_refl (0 : ℤ))]

variable (hS : IsoFree (S : Set Pt)) (hcert : ∀ i < NSTATES, ∀ c < 16, okI i c = true)
include hS hcert

lemma walk (j : ℕ) : idx S j < NSTATES ∧ key (idx S j) = skey S j ∧
    (∑ t ∈ Finset.range j, pop (colMask S ((t : ℤ) + 1))) + phiI (idx S j) ≤ 3 + j := by
  obtain ⟨hN, hk0, hp0⟩ := start
  induction j with
  | zero => simp [idx, hN, hk0, hp0, skey_zero S hstrip]
  | succ j ih =>
    obtain ⟨hi, hk, hs⟩ := ih
    obtain ⟨-, h1, h2, h3⟩ := cert_step S hS hcert hi hk
    refine ⟨h1, by simpa [idx] using h2, ?_⟩
    rw [Finset.sum_range_succ, ← popK_eq]
    simp only [idx]
    omega

lemma step (j : ℕ) : ent (idx S j) (colMask S ((j : ℤ) + 1)) % 2 = 0 ∧
    pop (colMask S ((j : ℤ) + 1)) + phiI (idx S (j + 1)) ≤ phiI (idx S j) + 1 := by
  obtain ⟨hi, hk, -⟩ := walk S hstrip hS hcert j
  obtain ⟨h0, -, -, h3⟩ := cert_step S hS hcert hi hk
  exact ⟨h0, by rw [← popK_eq]; simpa [idx] using h3⟩

omit hS hcert in
lemma card_col (x : ℤ) : (S.filter (fun P => P.1 = x)).card = pop (colMask S x) := by
  unfold pop
  rw [Finset.filter_congr (fun y hy => testBit_colMask S x (Finset.mem_range.1 hy))]
  symm
  refine Finset.card_bij (fun y _ => ((x, (y : ℤ)) : Pt)) ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter] at hy ⊢
    exact ⟨hy.2, trivial⟩
  · intro a _ b _ h
    simp only [Prod.mk.injEq, Nat.cast_inj, true_and] at h
    exact h
  · intro P hP
    simp only [Finset.mem_filter] at hP
    obtain ⟨hPS, hPx⟩ := hP
    have h := hstrip P hPS
    refine ⟨P.2.toNat, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨by have := h.2.2.2; omega, ?_⟩
      have e : ((x, ((P.2.toNat : ℕ) : ℤ)) : Pt) = P := by
        rw [Int.toNat_of_nonneg h.2.2.1, ← hPx]
      rw [e]; exact hPS
    · rw [Int.toNat_of_nonneg h.2.2.1, ← hPx]

omit hS hcert in
lemma card_eq_sum : S.card = ∑ i ∈ Finset.range n, pop (colMask S ((i : ℤ) + 1)) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun P => (P.1 - 1).toNat) (t := Finset.range n)]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [← card_col S hstrip]
    congr 1
    ext P
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro hP
    obtain ⟨h1, -, -, -⟩ := hstrip P hP
    constructor <;> intro e <;> omega
  · intro P hP
    obtain ⟨h1, h2, -, -⟩ := hstrip P hP
    refine Finset.mem_range.2 ?_
    show (P.1 - 1).toNat < n
    omega

lemma card_le3 : S.card ≤ n + 3 := by
  have := (walk S hstrip hS hcert n).2.2
  rw [← card_eq_sum S hstrip] at this
  omega

lemma tight_all (hcard : S.card = n + 3) :
    (∀ j < n, pop (colMask S ((j : ℤ) + 1)) + phiI (idx S (j + 1)) = phiI (idx S j) + 1) ∧
      phiI (idx S n) = 0 := by
  let f : ℕ → ℕ := fun j => (∑ i ∈ Finset.range j, pop (colMask S ((i : ℤ) + 1))) + phiI (idx S j)
  have hup : ∀ j, f j ≤ 3 + j := fun j => (walk S hstrip hS hcert j).2.2
  have hstep : ∀ j, f (j + 1) ≤ f j + 1 := by
    intro j
    have := (step S hstrip hS hcert j).2
    simp only [f, Finset.sum_range_succ]
    omega
  have hsum := card_eq_sum S hstrip
  have hfn : n + 3 ≤ f n := by simp only [f]; omega
  have hge : ∀ k, k ≤ n → n - k + 3 ≤ f (n - k) := by
    intro k
    induction k with
    | zero => intro _; simpa using hfn
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hstep (n - (k + 1))
      rw [show n - (k + 1) + 1 = n - k by omega] at h2
      omega
  have heq : ∀ j, j ≤ n → f j = j + 3 := by
    intro j hj
    have := hge (n - j) (by omega)
    rw [show n - (n - j) = j by omega] at this
    have := hup j
    omega
  refine ⟨fun j hj => ?_, ?_⟩
  · have h1 := heq (j + 1) (by omega)
    have h2 := heq j (by omega)
    simp only [f, Finset.sum_range_succ] at h1 h2
    omega
  · have := heq n le_rfl
    simp only [f] at this
    omega

end

end Four
end IsoStrip
