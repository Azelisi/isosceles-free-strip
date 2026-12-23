import IsoStrip.Growth.Shapes

/-!
# Excess 4 in seven rows and excess 5 in nine rows

Explicit isosceles-free sets: `T(n,7) ≥ n + 4` for even `n ≥ 18` and `T(n,9) ≥ n + 5` for even `n ≥ 32`.
Shapes are checked with bit masks for `n` up to a bound; for larger `n` a translate of a shape meets only one end of the set.
-/

open Finset

namespace IsoStrip
namespace Examples

open Shapes Periodic

/-- The shape does not occur for the row masks `R`. -/
def miss (R : ℕ → ℕ) (s : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  Nat.land (Nat.land (Nat.shiftRight (R s.2.1) s.1) (Nat.shiftRight (R s.2.2.2.1) s.2.2.1))
    (Nat.shiftRight (R s.2.2.2.2.2) s.2.2.2.2.1) == 0

lemma miss_spec {R : ℕ → ℕ} {s : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ} (h : miss R s = true) (z : ℕ) (h1 : (R s.2.1).testBit (z + s.1) = true)
    (h2 : (R s.2.2.2.1).testBit (z + s.2.2.1) = true) (h3 : (R s.2.2.2.2.2).testBit (z + s.2.2.2.2.1) = true) : False := by
  have h := beq_iff_eq.1 h
  change ((R s.2.1 >>> s.1) &&& (R s.2.2.2.1 >>> s.2.2.1)) &&& (R s.2.2.2.2.2 >>> s.2.2.2.2.1) = 0 at h
  have := congrArg (fun m => Nat.testBit m z) h
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit] at this
  rw [Nat.add_comm s.1, Nat.add_comm s.2.2.1, Nat.add_comm s.2.2.2.2.1, h1, h2, h3] at this
  simp at this

/-- `[a, b)` as a mask. -/
def seg (a b : ℕ) : ℕ := 2 ^ b - 2 ^ a

/-- The numbers `t = lo + 2 i < hi`. -/
def evens (lo c : ℕ) : List ℕ := (List.range c).map fun i => lo + 2 * i

/-- From finite checks to all `n`: a translate of a shape in `L n`, `n ≥ n0`, meets only one end and gives one in `L n0`. -/
lemma no_shape {k W n0 : ℕ} {L : ℕ → List (ℕ × ℕ)} {R : ℕ → ℕ → ℕ} {ns : List ℕ} (h0 : n0 ∈ ns)
    (hmask : ∀ n ∈ ns, ∀ P ∈ L n, (R n P.2).testBit P.1 = true)
    (hcheck : ((shapes k).all fun s => ns.all fun n => miss (R n) s) = true)
    (hsize : ((shapes k).all fun s => decide (s.1 ≤ W ∧ s.2.2.1 ≤ W ∧ s.2.2.2.2.1 ≤ W ∧ (s.1 = 0 ∨ s.2.2.1 = 0) ∧
      ¬ (s.2.1 = s.2.2.2.1 ∧ s.2.1 = s.2.2.2.2.2))) = true)
    {n : ℕ} (hn : n ∈ ns ∨ n0 ≤ n)
    (hend : n0 ≤ n → ∀ P ∈ L n, ∀ Q ∈ L n, ∀ T ∈ L n, ¬ (P.2 = Q.2 ∧ P.2 = T.2) →
      P.1 ≤ Q.1 + W → Q.1 ≤ P.1 + W → P.1 ≤ T.1 + W → T.1 ≤ P.1 + W → Q.1 ≤ T.1 + W → T.1 ≤ Q.1 + W →
      (P ∈ L n0 ∧ Q ∈ L n0 ∧ T ∈ L n0) ∨
      (n - n0 ≤ P.1 ∧ n - n0 ≤ Q.1 ∧ n - n0 ≤ T.1 ∧
        (P.1 - (n - n0), P.2) ∈ L n0 ∧ (Q.1 - (n - n0), Q.2) ∈ L n0 ∧ (T.1 - (n - n0), T.2) ∈ L n0)) :
    ∀ s ∈ shapes k, ∀ x x' x'' : ℕ, (∃ z : ℤ, (x : ℤ) = z + s.1 ∧ (x' : ℤ) = z + s.2.2.1 ∧ (x'' : ℤ) = z + s.2.2.2.2.1) →
      (x, s.2.1) ∈ (L n).toFinset → (x', s.2.2.2.1) ∈ (L n).toFinset → (x'', s.2.2.2.2.2) ∈ (L n).toFinset → False := by
  intro s hs x x' x'' ⟨z, h1, h2, h3⟩ m1 m2 m3
  rw [List.mem_toFinset] at m1 m2 m3
  obtain ⟨w1, w2, w3, w4, w5⟩ := of_decide_eq_true (List.all_eq_true.1 hsize s hs)
  -- the finite case
  have fin : ∀ n ∈ ns, ∀ x x' x'' : ℕ, ∀ z : ℤ, (x : ℤ) = z + s.1 → (x' : ℤ) = z + s.2.2.1 → (x'' : ℤ) = z + s.2.2.2.2.1 →
      (x, s.2.1) ∈ L n → (x', s.2.2.2.1) ∈ L n → (x'', s.2.2.2.2.2) ∈ L n → False := by
    intro n hn x x' x'' z h1 h2 h3 m1 m2 m3
    obtain ⟨y, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ z by omega)
    obtain rfl : x = y + s.1 := by omega
    obtain rfl : x' = y + s.2.2.1 := by omega
    obtain rfl : x'' = y + s.2.2.2.2.1 := by omega
    exact miss_spec (List.all_eq_true.1 (List.all_eq_true.1 hcheck s hs) n hn) y (hmask n hn _ m1) (hmask n hn _ m2) (hmask n hn _ m3)
  rcases hn with hn | hn
  · exact fin n hn x x' x'' z h1 h2 h3 m1 m2 m3
  rcases hend hn _ m1 _ m2 _ m3 w5 (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
    (by dsimp only; omega) (by dsimp only; omega) with ⟨a, b, c⟩ | ⟨a, b, c, a', b', c'⟩
  · exact fin n0 h0 x x' x'' z h1 h2 h3 a b c
  · dsimp only at a b c a' b' c'
    exact fin n0 h0 _ _ _ (z - ((n - n0 : ℕ) : ℤ)) (by rw [Nat.cast_sub a]; omega) (by rw [Nat.cast_sub b]; omega)
      (by rw [Nat.cast_sub c]; omega) a' b' c'

/-- The conclusion for the strip. -/
lemma le_T_of {n k c : ℕ} {L : List (ℕ × ℕ)} (hin : ∀ P ∈ L, 1 ≤ P.1 ∧ P.1 ≤ n ∧ P.2 < k) (hnd : L.Nodup) (hc : L.length = c)
    (hf : IsoFree ((L.toFinset.image fun P : ℕ × ℕ => ((P.1 : ℤ), (P.2 : ℤ)) : Finset Pt) : Set Pt)) : c ≤ T Iso n k := by
  have h := le_T (F := Iso) (n := n) (k := k) (S := L.toFinset.image fun P : ℕ × ℕ => ((P.1 : ℤ), (P.2 : ℤ))) (fun P hP => by
    obtain ⟨Q, hQ, rfl⟩ := mem_image.1 hP
    have := hin Q (List.mem_toFinset.1 hQ)
    simp only [InStrip]; omega) (free_iso.2 hf)
  rwa [card_image_of_injective _ (fun P Q h => Prod.ext (by exact_mod_cast (Prod.mk.inj h).1) (by exact_mod_cast (Prod.mk.inj h).2)),
    List.toFinset_card_of_nodup hnd, hc] at h

/-! ### Seven rows -/

def L7 (n : ℕ) : List (ℕ × ℕ) :=
  [(1, 3), (1, 4), (1, 6), (2, 0), (4, 0), (4, 1), (n, 3), (n, 4), (n, 6), (n - 1, 0), (n - 3, 0), (n - 3, 1)] ++
    (List.range (n - 8)).map fun i => (i + 5, 2)

def R7 (n y : ℕ) : ℕ :=
  [2 ^ 2 + 2 ^ 4 + 2 ^ (n - 1) + 2 ^ (n - 3), 2 ^ 4 + 2 ^ (n - 3), seg 5 (n - 3), 2 ^ 1 + 2 ^ n, 2 ^ 1 + 2 ^ n, 0, 2 ^ 1 + 2 ^ n].getD y 0

/-- Membership in the set for seven rows. -/
def M7 (n x y : ℕ) : Prop := (y = 3 ∨ y = 4 ∨ y = 6) ∧ (x = 1 ∨ x = n) ∨
    y = 0 ∧ (x = 2 ∨ x = 4 ∨ x + 1 = n ∨ x + 3 = n) ∨ y = 1 ∧ (x = 4 ∨ x + 3 = n) ∨ y = 2 ∧ 5 ≤ x ∧ x + 4 ≤ n

lemma mem7 {n x y : ℕ} (hn : 18 ≤ n) : (x, y) ∈ L7 n ↔ M7 n x y := by
  simp only [L7, M7, List.mem_append, List.mem_cons, List.mem_map, List.mem_range, Prod.mk.injEq, List.not_mem_nil, or_false]
  constructor
  · rintro (h | ⟨i, hi, rfl, rfl⟩)
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp <;> omega
    · right; right; right; omega
  · rintro (⟨rfl | rfl | rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl | h | h⟩ | ⟨rfl, rfl | h⟩ | ⟨rfl, h1, h2⟩)
    any_goals (left; simp; done)
    · left; obtain rfl : x = n - 1 := by omega
      simp
    · left; obtain rfl : x = n - 3 := by omega
      simp
    · left; obtain rfl : x = n - 3 := by omega
      simp
    · exact Or.inr ⟨x - 5, by omega, by omega, rfl⟩

lemma mask7 : ∀ n ∈ evens 18 15, ∀ P ∈ L7 n, (R7 n P.2).testBit P.1 = true := by decide +kernel

lemma check7 : ((shapes 7).all fun s => (evens 18 15).all fun n => miss (R7 n) s) = true := by decide +kernel

lemma size7 : ((shapes 7).all fun s => decide (s.1 ≤ 36 ∧ s.2.2.1 ≤ 36 ∧ s.2.2.2.2.1 ≤ 36 ∧ (s.1 = 0 ∨ s.2.2.1 = 0) ∧
    ¬ (s.2.1 = s.2.2.2.1 ∧ s.2.1 = s.2.2.2.2.2))) = true := by decide +kernel

lemma nodup7 {n : ℕ} (hn : 18 ≤ n) : (L7 n).Nodup := by
  refine List.nodup_append.2 ⟨?_, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false, not_or, not_and, List.nodup_nil, not_false_eq_true,
      and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · exact List.nodup_range.map fun a b h => by have := (Prod.mk.inj h).1; omega
  · intro P hP Q hQ
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hQ
    rintro rfl
    simp at hP

/-- **Seven rows** (Paper B, Proposition 20). -/
theorem seven {n : ℕ} (hn : 18 ≤ n) (he : n % 2 = 0) : n + 4 ≤ T Iso n 7 := by
  refine le_T_of (L := L7 n) (fun ⟨x, y⟩ hP => ?_) (nodup7 hn) (by simp [L7]; omega) (isoFree_of (k := 7) (fun ⟨x, y⟩ hP => ?_) ?_ ?_ ?_)
  · have := (mem7 hn).1 hP; unfold M7 at this; dsimp only; omega
  · have := (mem7 hn).1 (List.mem_toFinset.1 hP); unfold M7 at this; dsimp only; omega
  · intro a b m y y' h1 h2 h3 hab hm
    rw [List.mem_toFinset, mem7 hn] at h1 h2 h3
    unfold M7 at h1 h2 h3
    rcases h1 with ⟨rfl | rfl | rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;> omega
  · intro c x y y' m h1 h2 h3 hy hm
    rw [List.mem_toFinset, mem7 hn] at h1 h2 h3
    unfold M7 at h1 h2 h3
    rcases h1 with ⟨rfl | rfl | rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;> omega
  · refine no_shape (W := 36) (n0 := 46) (by decide) mask7 check7 size7 ?_ ?_
    · by_cases h : 46 ≤ n
      · exact Or.inr h
      · left; simp only [evens, List.mem_map, List.mem_range]; exact ⟨(n - 18) / 2, by omega, by omega⟩
    · rintro hn' ⟨x, y⟩ h1 ⟨x', y'⟩ h2 ⟨x'', y''⟩ h3 hne a1 a2 a3 a4 a5 a6
      rw [mem7 hn] at h1 h2 h3
      simp only [mem7 (show 18 ≤ 46 by norm_num)]
      dsimp only at hne a1 a2 a3 a4 a5 a6 ⊢
      have near : ∀ u v, M7 n u v → u ≤ 41 → M7 46 u v := by intro u v h hu; unfold M7 at h ⊢; omega
      have far : ∀ u v, M7 n u v → n - 41 ≤ u → n - 46 ≤ u ∧ M7 46 (u - (n - 46)) v := by intro u v h hu; unfold M7 at h ⊢; omega
      have mid : ∀ u v, M7 n u v → u ≤ 4 ∨ n - 3 ≤ u ∨ v = 2 := by intro u v h; unfold M7 at h; omega
      by_cases hl : x ≤ 4 ∨ x' ≤ 4 ∨ x'' ≤ 4
      · exact Or.inl ⟨near _ _ h1 (by omega), near _ _ h2 (by omega), near _ _ h3 (by omega)⟩
      by_cases hr : n - 3 ≤ x ∨ n - 3 ≤ x' ∨ n - 3 ≤ x''
      · have b1 := far _ _ h1 (by omega)
        have b2 := far _ _ h2 (by omega)
        have b3 := far _ _ h3 (by omega)
        exact Or.inr ⟨b1.1, b2.1, b3.1, b1.2, b2.2, b3.2⟩
      · have b1 := mid _ _ h1
        have b2 := mid _ _ h2
        have b3 := mid _ _ h3
        omega

/-! ### Nine rows -/

def L9 (n : ℕ) : List (ℕ × ℕ) :=
  [(1, 0), (1, 1), (1, 7), (1, 8), (n - 5, 5), (n - 4, 5), (n - 3, 5), (n - 1, 5), (n - 1, 6), (n, 0), (n, 1), (n, 7)] ++
    ((List.range 12).map (fun i => (i + 2, 2)) ++ (List.range (n - 19)).map fun i => (i + 14, 3))

def R9 (n y : ℕ) : ℕ :=
  [2 ^ 1 + 2 ^ n, 2 ^ 1 + 2 ^ n, seg 2 14, seg 14 (n - 5), 0, 2 ^ (n - 5) + 2 ^ (n - 4) + 2 ^ (n - 3) + 2 ^ (n - 1), 2 ^ (n - 1),
    2 ^ 1 + 2 ^ n, 2 ^ 1].getD y 0

/-- Membership in the set for nine rows. -/
def M9 (n x y : ℕ) : Prop := (y = 0 ∨ y = 1 ∨ y = 7) ∧ (x = 1 ∨ x = n) ∨ y = 8 ∧ x = 1 ∨
    y = 5 ∧ (x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 1 = n) ∨ y = 6 ∧ x + 1 = n ∨ y = 2 ∧ 2 ≤ x ∧ x ≤ 13 ∨
    y = 3 ∧ 14 ≤ x ∧ x + 6 ≤ n

lemma mem9 {n x y : ℕ} (hn : 32 ≤ n) : (x, y) ∈ L9 n ↔ M9 n x y := by
  simp only [L9, M9, List.mem_append, List.mem_cons, List.mem_map, List.mem_range, Prod.mk.injEq, List.not_mem_nil, or_false]
  constructor
  · rintro (h | ⟨i, hi, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩)
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp <;> omega
    · right; right; right; right; left; omega
    · right; right; right; right; right; omega
  · rintro (⟨rfl | rfl | rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, h | h | h | h⟩ | ⟨rfl, h⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩)
    any_goals (left; simp; done)
    · left; obtain rfl : x = n - 5 := by omega
      simp
    · left; obtain rfl : x = n - 4 := by omega
      simp
    · left; obtain rfl : x = n - 3 := by omega
      simp
    · left; obtain rfl : x = n - 1 := by omega
      simp
    · left; obtain rfl : x = n - 1 := by omega
      simp
    · exact Or.inr (Or.inl ⟨x - 2, by omega, by omega, rfl⟩)
    · exact Or.inr (Or.inr ⟨x - 14, by omega, by omega, rfl⟩)

lemma mask9 : ∀ n ∈ evens 32 29, ∀ P ∈ L9 n, (R9 n P.2).testBit P.1 = true := by decide +kernel

lemma check9 : ((shapes 9).all fun s => (evens 32 29).all fun n => miss (R9 n) s) = true := by decide +kernel

lemma size9 : ((shapes 9).all fun s => decide (s.1 ≤ 64 ∧ s.2.2.1 ≤ 64 ∧ s.2.2.2.2.1 ≤ 64 ∧ (s.1 = 0 ∨ s.2.2.1 = 0) ∧
    ¬ (s.2.1 = s.2.2.2.1 ∧ s.2.1 = s.2.2.2.2.2))) = true := by decide +kernel

lemma nodup9 {n : ℕ} (hn : 32 ≤ n) : (L9 n).Nodup := by
  refine List.nodup_append.2 ⟨?_, List.nodup_append.2 ⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false, not_or, not_and, List.nodup_nil, not_false_eq_true,
      and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · exact List.nodup_range.map fun a b h => by have := (Prod.mk.inj h).1; omega
  · exact List.nodup_range.map fun a b h => by have := (Prod.mk.inj h).1; omega
  · intro P hP Q hQ
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hP
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hQ
    simp
  · intro P hP Q hQ
    rcases List.mem_append.1 hQ with hQ | hQ <;> obtain ⟨i, -, rfl⟩ := List.mem_map.1 hQ <;> rintro rfl <;> simp at hP

lemma near9 {n u v : ℕ} (hn : 88 ≤ n) (h : M9 n u v) (hu : u ≤ 77) : M9 88 u v := by
  unfold M9 at h
  rcases h with ⟨hv, h⟩ | ⟨hv, h⟩ | ⟨hv, h⟩ | ⟨hv, h⟩ | ⟨hv, h⟩ | ⟨hv, h⟩
  · exact Or.inl ⟨hv, by omega⟩
  · exact Or.inr (Or.inl ⟨hv, h⟩)
  · omega
  · omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hv, h⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hv, by omega⟩))))

lemma far9 {n u v : ℕ} (hn : 88 ≤ n) (h : M9 n u v) (hu : n - 69 ≤ u) : n - 88 ≤ u ∧ M9 88 (u - (n - 88)) v := by
  refine ⟨by omega, ?_⟩
  unfold M9 at h
  rcases h with ⟨hv, h⟩ | ⟨hv, h⟩ | ⟨hv, h⟩ | ⟨hv, h⟩ | ⟨hv, h⟩ | ⟨hv, h⟩
  · exact Or.inl ⟨hv, by omega⟩
  · omega
  · exact Or.inr (Or.inr (Or.inl ⟨hv, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hv, by omega⟩)))
  · omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hv, by omega⟩))))

lemma mid9 {n u v : ℕ} (hn : 32 ≤ n) (h : M9 n u v) : u ≤ 13 ∨ n - 5 ≤ u ∨ v = 3 := by
  unfold M9 at h
  rcases h with ⟨hv, h⟩ | ⟨hv, h⟩ | ⟨hv, h⟩ | ⟨hv, h⟩ | ⟨hv, h⟩ | ⟨hv, h⟩ <;> omega

lemma alpha9 {n a b m y y' : ℕ} (hn : 32 ≤ n) (he : n % 2 = 0) (h1 : M9 n a y) (h2 : M9 n b y) (h3 : M9 n m y') (hab : a < b)
    (hm : a + b = 2 * m) : y' = y := by
  unfold M9 at h1 h2 h3
  rcases h1 with ⟨rfl | rfl | rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;> omega

lemma beta9 {n c x y y' m : ℕ} (hn : 32 ≤ n) (h1 : M9 n c y) (h2 : M9 n c y') (h3 : M9 n x m) (hy : y < y')
    (hm : y + y' = 2 * m) : x = c := by
  unfold M9 at h1 h2 h3
  rcases h1 with ⟨rfl | rfl | rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;> omega

/-- **Nine rows** (Paper B, Proposition 21). -/
theorem nine {n : ℕ} (hn : 32 ≤ n) (he : n % 2 = 0) : n + 5 ≤ T Iso n 9 := by
  refine le_T_of (L := L9 n) (fun ⟨x, y⟩ hP => ?_) (nodup9 hn) (by simp [L9]; omega) (isoFree_of (k := 9) (fun ⟨x, y⟩ hP => ?_) ?_ ?_ ?_)
  · have := (mem9 hn).1 hP; unfold M9 at this; dsimp only; omega
  · have := (mem9 hn).1 (List.mem_toFinset.1 hP); unfold M9 at this; dsimp only; omega
  · intro a b m y y' h1 h2 h3 hab hm
    rw [List.mem_toFinset, mem9 hn] at h1 h2 h3
    exact alpha9 hn he h1 h2 h3 hab hm
  · intro c x y y' m h1 h2 h3 hy hm
    rw [List.mem_toFinset, mem9 hn] at h1 h2 h3
    exact beta9 hn h1 h2 h3 hy hm
  · refine no_shape (W := 64) (n0 := 88) (by decide) mask9 check9 size9 ?_ ?_
    · by_cases h : 88 ≤ n
      · exact Or.inr h
      · left; simp only [evens, List.mem_map, List.mem_range]; exact ⟨(n - 32) / 2, by omega, by omega⟩
    · rintro hn' ⟨x, y⟩ h1 ⟨x', y'⟩ h2 ⟨x'', y''⟩ h3 hne a1 a2 a3 a4 a5 a6
      rw [mem9 hn] at h1 h2 h3
      simp only [mem9 (show 32 ≤ 88 by norm_num)]
      dsimp only at hne a1 a2 a3 a4 a5 a6 ⊢
      by_cases hl : x ≤ 13 ∨ x' ≤ 13 ∨ x'' ≤ 13
      · exact Or.inl ⟨near9 hn' h1 (by omega), near9 hn' h2 (by omega), near9 hn' h3 (by omega)⟩
      by_cases hr : n - 5 ≤ x ∨ n - 5 ≤ x' ∨ n - 5 ≤ x''
      · have b1 := far9 hn' h1 (by omega)
        have b2 := far9 hn' h2 (by omega)
        have b3 := far9 hn' h3 (by omega)
        exact Or.inr ⟨b1.1, b2.1, b3.1, b1.2, b2.2, b3.2⟩
      · have b1 := mid9 hn h1
        have b2 := mid9 hn h2
        have b3 := mid9 hn h3
        omega

end Examples
end IsoStrip
