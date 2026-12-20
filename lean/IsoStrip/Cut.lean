import IsoStrip.Basic

/-!
# Cutting lemma (lem:cut)

Stated for `k` rows and an excess threshold `t` with `k ≤ t + 2`; the paper's case is `k = 4`,
`t = 2`: if `S` is admissible on a strip of length `n` with `|S| ≥ n + t + 1` and every admissible
set on a shorter strip has at most `m + t` points, then `P(c) ∈ [1, t]` for `1 ≤ c ≤ n - 1` and
`P(n) ∈ [t + 1, 2t]`.
-/

namespace IsoStrip

def NoFullCol (k : ℤ) (S : Finset Pt) : Prop := ∀ x, ∃ y, 0 ≤ y ∧ y < k ∧ (x, y) ∉ S

/-- Isosceles-free, inside `[1,n] × [0,k)`, and without a full column. -/
def Admissible (n k : ℤ) (S : Finset Pt) : Prop :=
  (∀ P ∈ S, InStrip n k P) ∧ IsoFree (S : Set Pt) ∧ NoFullCol k S

/-- The excess `P(c) = |S ∩ ([1,c] × rows)| - c`. -/
def excess (S : Finset Pt) (c : ℤ) : ℤ := ((S.filter (fun P => P.1 ≤ c)).card : ℤ) - c

section
variable {n k : ℤ} {S : Finset Pt}

lemma Admissible.left (hS : Admissible n k S) (c : ℤ) :
    Admissible c k (S.filter (fun P => P.1 ≤ c)) := by
  obtain ⟨h1, h2, h3⟩ := hS
  refine ⟨fun P hP => ?_, h2.mono (by intro P hP; simp at hP; exact hP.1), fun x => ?_⟩
  · rw [Finset.mem_filter] at hP
    obtain ⟨a, b, c', d⟩ := h1 P hP.1
    exact ⟨a, hP.2, c', d⟩
  · obtain ⟨y, hy0, hy1, hy⟩ := h3 x
    exact ⟨y, hy0, hy1, fun h => hy (Finset.mem_filter.mp h).1⟩

/-- The part right of column `c`, translated to start at column `1`. -/
def rightPart (S : Finset Pt) (c : ℤ) : Finset Pt :=
  (S.filter (fun P => ¬ P.1 ≤ c)).image (fun P => P + (-c, 0))

lemma card_rightPart (S : Finset Pt) (c : ℤ) :
    (rightPart S c).card = (S.filter (fun P => ¬ P.1 ≤ c)).card :=
  Finset.card_image_of_injective _ (add_left_injective _)

lemma Admissible.right (hS : Admissible n k S) (c : ℤ) :
    Admissible (n - c) k (rightPart S c) := by
  obtain ⟨h1, h2, h3⟩ := hS
  refine ⟨?_, ?_, fun x => ?_⟩
  · intro P hP
    simp only [rightPart, Finset.mem_image, Finset.mem_filter] at hP
    obtain ⟨Q, ⟨hQ, hQc⟩, rfl⟩ := hP
    obtain ⟨a, b, c', d⟩ := h1 Q hQ
    simp only [InStrip, Prod.fst_add, Prod.snd_add] at *
    omega
  · intro A hA B hB C hC
    simp only [rightPart, Finset.coe_image, Set.mem_image, Finset.mem_coe,
      Finset.mem_filter] at hA hB hC
    obtain ⟨A', ⟨hA', -⟩, rfl⟩ := hA
    obtain ⟨B', ⟨hB', -⟩, rfl⟩ := hB
    obtain ⟨C', ⟨hC', -⟩, rfl⟩ := hC
    rw [isIso_translate]
    exact h2 A' hA' B' hB' C' hC'
  · obtain ⟨y, hy0, hy1, hy⟩ := h3 (x + c)
    refine ⟨y, hy0, hy1, fun h => hy ?_⟩
    simp only [rightPart, Finset.mem_image, Finset.mem_filter] at h
    obtain ⟨Q, ⟨hQ, -⟩, hQe⟩ := h
    have : Q = (x + c, y) := by
      rw [Prod.ext_iff] at hQe ⊢
      simp only [Prod.fst_add, Prod.snd_add] at hQe
      constructor <;> omega
    rwa [← this]

lemma card_split (S : Finset Pt) (c : ℤ) :
    (S.card : ℤ) = (S.filter (fun P => P.1 ≤ c)).card + (rightPart S c).card := by
  rw [card_rightPart]
  exact_mod_cast (Finset.card_filter_add_card_filter_not _).symm

/-- A single admissible column has at most `k - 1` points. -/
lemma card_le_of_one_col (hS : Admissible 1 k S) : (S.card : ℤ) ≤ k - 1 := by
  obtain ⟨h1, -, h3⟩ := hS
  obtain ⟨y, hy0, hy1, hy⟩ := h3 1
  have hsub : S ⊆ ((Finset.Ico (0 : ℤ) k).image (fun y => ((1 : ℤ), y))).erase (1, y) := by
    intro P hP
    obtain ⟨a, b, c, d⟩ := h1 P hP
    rw [Finset.mem_erase, Finset.mem_image]
    refine ⟨fun h => hy (h ▸ hP), P.2, Finset.mem_Ico.mpr ⟨c, d⟩, ?_⟩
    ext <;> simp; omega
  have hmem : ((1 : ℤ), y) ∈ (Finset.Ico (0 : ℤ) k).image (fun y => ((1 : ℤ), y)) :=
    Finset.mem_image.mpr ⟨y, Finset.mem_Ico.mpr ⟨hy0, hy1⟩, rfl⟩
  have h := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hmem] at h
  have h2 := (Finset.card_image_le (s := Finset.Ico (0 : ℤ) k) (f := fun y => ((1 : ℤ), y)))
  rw [Int.card_Ico] at h2
  have h3 : ((k - 0).toNat : ℤ) = k := by omega
  omega

end

/-- `lem:cut`. -/
theorem cutting {n k t : ℤ} (hk : k ≤ t + 2) (hn : 1 ≤ n) {S : Finset Pt}
    (hS : Admissible n k S) (hbig : n + t < S.card)
    (hmin : ∀ m, 1 ≤ m → m < n → ∀ S' : Finset Pt, Admissible m k S' → (S'.card : ℤ) ≤ m + t) :
    2 ≤ n ∧ (∀ c, 1 ≤ c → c ≤ n - 1 → 1 ≤ excess S c ∧ excess S c ≤ t) ∧
      t < excess S n ∧ excess S n ≤ 2 * t := by
  have hn2 : 2 ≤ n := by
    by_contra h
    have : n = 1 := by omega
    subst this
    have := card_le_of_one_col hS
    omega
  have hcut : ∀ c, 1 ≤ c → c ≤ n - 1 → 1 ≤ excess S c ∧ excess S c ≤ t := by
    intro c hc1 hc2
    have hL := hmin c hc1 (by omega) _ (hS.left c)
    have hR := hmin (n - c) (by omega) (by omega) _ (hS.right c)
    have hsplit := card_split S c
    unfold excess
    constructor <;> omega
  have hall : S.filter (fun P => P.1 ≤ n) = S :=
    Finset.filter_true_of_mem fun P hP => (hS.1 P hP).2.1
  have hlast := hcut (n - 1) (by omega) le_rfl
  have hR := hmin 1 le_rfl (by omega) _ (by simpa using hS.right (n - 1))
  have hsplit := card_split S (n - 1)
  refine ⟨hn2, hcut, ?_, ?_⟩ <;> unfold excess at * <;> rw [hall] <;> omega

/-- The paper's case: four rows, `T(m,4) ≤ m + 2` on shorter strips. -/
theorem cutting_four {n : ℤ} (hn : 1 ≤ n) {S : Finset Pt}
    (hS : Admissible n 4 S) (hbig : n + 3 ≤ S.card)
    (hmin : ∀ m, 1 ≤ m → m < n → ∀ S' : Finset Pt, Admissible m 4 S' → (S'.card : ℤ) ≤ m + 2) :
    2 ≤ n ∧ (∀ c, 1 ≤ c → c ≤ n - 1 → excess S c = 1 ∨ excess S c = 2) ∧
      (excess S n = 3 ∨ excess S n = 4) := by
  obtain ⟨h1, h2, h3, h4⟩ := cutting (t := 2) (by norm_num) hn hS (by omega) hmin
  refine ⟨h1, fun c hc1 hc2 => ?_, by omega⟩
  have := h2 c hc1 hc2
  omega

end IsoStrip
