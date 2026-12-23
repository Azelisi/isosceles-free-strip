import IsoStrip.Three.Upper

/-! # Three rows, even `n ≥ 6`: an isosceles-free set with `n + 2` points -/

namespace IsoStrip
namespace Three

def lowerSet (n : ℤ) : Finset Pt :=
  {(1, 0), (1, 1), (n, 0), (n, 1)} ∪ (Finset.Icc 2 (n - 1)).image (fun x => (x, 2))

lemma mem_lowerSet {n : ℤ} {P : Pt} : P ∈ lowerSet n ↔
    P = (1, 0) ∨ P = (1, 1) ∨ P = (n, 0) ∨ P = (n, 1) ∨ (2 ≤ P.1 ∧ P.1 ≤ n - 1 ∧ P.2 = 2) := by
  simp only [lowerSet, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro (h | ⟨x, ⟨h1, h2⟩, rfl⟩)
    · tauto
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, rfl⟩)))
  · rintro (h | h | h | h | ⟨h1, h2, h3⟩)
    · tauto
    · tauto
    · tauto
    · tauto
    · exact Or.inr ⟨P.1, ⟨h1, h2⟩, by ext <;> simp [h3]⟩

lemma sq_gap {u v d : ℤ} (hv : 1 ≤ |v|) (hd : d = 1 ∨ d = 4) : u ^ 2 ≠ v ^ 2 + d := by
  intro h
  have hu := sq_abs u; have hv2 := sq_abs v
  have ha : 0 ≤ |u| := abs_nonneg u
  rcases le_or_gt |u| |v| with hle | hlt
  · have : |u| ^ 2 ≤ |v| ^ 2 := by nlinarith
    rcases hd with rfl | rfl <;> nlinarith
  · have : |v| + 1 ≤ |u| := by omega
    have : (|v| + 1) ^ 2 ≤ |u| ^ 2 := by nlinarith
    rcases hd with rfl | rfl
    · nlinarith
    · have hv1 : |v| = 1 := by nlinarith
      rw [hv1] at this
      have : |u| ^ 2 = 5 := by nlinarith
      have : |u| ≤ 2 := by nlinarith
      have : 2 ≤ |u| := by nlinarith
      have : |u| = 2 := by omega
      nlinarith

theorem lowerSet_apex {n : ℤ} (hn : 6 ≤ n) (he : Even n) {X Y Z : Pt}
    (hX : X ∈ lowerSet n) (hY : Y ∈ lowerSet n) (hZ : Z ∈ lowerSet n)
    (hc : cross X Y Z ≠ 0) : d2 X Y ≠ d2 X Z := by
  obtain ⟨m, rfl⟩ := he
  intro hd
  rw [mem_lowerSet] at hX hY hZ
  obtain ⟨x1, x2⟩ := X; obtain ⟨y1, y2⟩ := Y; obtain ⟨z1, z2⟩ := Z
  simp only [Prod.mk.injEq] at hX hY hZ
  simp only [d2, cross] at hd hc
  rcases hX with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hx1, hx2, rfl⟩ <;>
  rcases hY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hy1, hy2, rfl⟩ <;>
  rcases hZ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hz1, hz2, rfl⟩ <;>
  first
    | (apply hc; ring1)
    | omega
    | nlinarith
    | (have hne : y1 ≠ z1 := by rintro rfl; exact hc (by ring)
       rcases lt_or_gt_of_ne hne with h | h <;>
       first
         | nlinarith [mul_pos (sub_pos.2 h) (by linarith : (0:ℤ) < y1 + z1 - 2)]
         | nlinarith [mul_pos (sub_pos.2 h) (by linarith : (0:ℤ) < 4 * m - y1 - z1)])
    | (have e : (2 * m - 1) * (2 * x1 - 2 * m - 1) = (x1 - 1) ^ 2 - (x1 - (m + m)) ^ 2 := by ring
       have hb : (2 * m - 1) * (2 * x1 - 2 * m - 1) ≤ 3 ∧ -3 ≤ (2 * m - 1) * (2 * x1 - 2 * m - 1) := by
         constructor <;> nlinarith
       rcases le_or_gt (2 * x1 - 2 * m - 1) 0 with ht | ht
       · have ht' : 2 * x1 - 2 * m - 1 ≤ -1 := by omega
         nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ 2 * m - 6) (by linarith : (0:ℤ) ≤ -(2 * x1 - 2 * m - 1) - 1)]
       · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ 2 * m - 6) (by linarith : (0:ℤ) ≤ (2 * x1 - 2 * m - 1) - 1)])
    | exact sq_gap (u := x1 - y1) (v := x1 - 1) (d := 1) (le_abs.2 (Or.inl (by omega))) (Or.inl rfl) (by linarith)
    | exact sq_gap (u := x1 - y1) (v := x1 - 1) (d := 4) (le_abs.2 (Or.inl (by omega))) (Or.inr rfl) (by linarith)
    | exact sq_gap (u := x1 - y1) (v := x1 - (m + m)) (d := 1) (le_abs.2 (Or.inr (by omega))) (Or.inl rfl) (by linarith)
    | exact sq_gap (u := x1 - y1) (v := x1 - (m + m)) (d := 4) (le_abs.2 (Or.inr (by omega))) (Or.inr rfl) (by linarith)
    | exact sq_gap (u := x1 - z1) (v := x1 - 1) (d := 1) (le_abs.2 (Or.inl (by omega))) (Or.inl rfl) (by linarith)
    | exact sq_gap (u := x1 - z1) (v := x1 - 1) (d := 4) (le_abs.2 (Or.inl (by omega))) (Or.inr rfl) (by linarith)
    | exact sq_gap (u := x1 - z1) (v := x1 - (m + m)) (d := 1) (le_abs.2 (Or.inr (by omega))) (Or.inl rfl) (by linarith)
    | exact sq_gap (u := x1 - z1) (v := x1 - (m + m)) (d := 4) (le_abs.2 (Or.inr (by omega))) (Or.inr rfl) (by linarith)

theorem lowerSet_isoFree {n : ℤ} (hn : 6 ≤ n) (he : Even n) : IsoFree (lowerSet n : Set Pt) := by
  intro A hA B hB C hC h
  rcases h with ⟨hc, hd | hd | hd⟩
  · exact lowerSet_apex hn he hA hB hC hc hd
  · have hc' : cross B A C ≠ 0 := by rw [cross_swap, cross_rotate]; exact neg_ne_zero.2 hc
    exact lowerSet_apex hn he hB hA hC hc' hd
  · have hc' : cross C A B ≠ 0 := by rw [cross_rotate, cross_rotate]; exact hc
    exact lowerSet_apex hn he hC hA hB hc' hd

lemma lowerSet_strip {n : ℤ} (hn : 6 ≤ n) : ∀ P ∈ lowerSet n, InStrip n 3 P := by
  intro P hP
  rw [mem_lowerSet] at hP
  rcases hP with rfl | rfl | rfl | rfl | ⟨h1, h2, h3⟩ <;> simp only [InStrip] <;> omega

lemma lowerSet_card {n : ℤ} (hn : 6 ≤ n) : ((lowerSet n).card : ℤ) = n + 2 := by
  unfold lowerSet
  rw [Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h), Int.card_Icc]
    have h4 : ({(1, 0), (1, 1), (n, 0), (n, 1)} : Finset Pt).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
      · simp only [ne_eq, Prod.mk.injEq]; omega
      · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
      · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
    rw [h4]; push_cast; omega
  · rw [Finset.disjoint_left]
    intro P hP hP'
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image] at hP hP'
    obtain ⟨x, -, rfl⟩ := hP'
    rcases hP with h | h | h | h <;> simp [Prod.mk.injEq] at h

/-- Wu's conjecture for even `n`: `T(n,3) = n + 2` for even `n ≥ 6`. -/
theorem wu_even (n : ℤ) (hn : 6 ≤ n) (he : Even n) :
    (∃ S : Finset Pt, (∀ P ∈ S, InStrip n 3 P) ∧ IsoFree (S : Set Pt) ∧ (S.card : ℤ) = n + 2) ∧
    ∀ S : Finset Pt, (∀ P ∈ S, InStrip n 3 P) → IsoFree (S : Set Pt) → (S.card : ℤ) ≤ n + 2 :=
  ⟨⟨lowerSet n, lowerSet_strip hn, lowerSet_isoFree hn he, lowerSet_card hn⟩,
    fun S hs hf => card_le n (by omega) S hs hf⟩

end Three
end IsoStrip
