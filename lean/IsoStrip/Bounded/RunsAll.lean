import IsoStrip.Bounded.Runs

/-!
# Long blocks lie in one row (Paper B, Proposition 22) for `2 ≤ k ≤ 8`
-/

open Finset

namespace IsoStrip
namespace Runs

theorem s2 : search 2 2 = true := by decide +kernel
theorem s3 : search 3 3 = true := by decide +kernel
theorem s4 : search 4 6 = true := by decide +kernel
theorem s5 : search 5 10 = true := by decide +kernel
theorem s6 : search 6 11 = true := by decide +kernel
theorem s7 : search 7 23 = true := by decide +kernel
theorem s8 : search 8 40 = true := by decide +kernel

/-- The numbers `L_k`. -/
def len : ℕ → ℕ
  | 2 => 2
  | 3 => 3
  | 4 => 6
  | 5 => 10
  | 6 => 11
  | 7 => 23
  | 8 => 40
  | _ => 0

/-- Words of length `L_k`. -/
def word : ℕ → List ℕ
  | 2 => [0, 1]
  | 3 => [0, 1, 2]
  | 4 => [0, 2, 3, 0, 1, 3]
  | 5 => [0, 2, 3, 0, 1, 3, 4, 1, 2, 4]
  | 6 => [0, 1, 3, 4, 1, 2, 4, 5, 2, 3, 5]
  | 7 => [2, 4, 6, 1, 3, 5, 0, 2, 4, 6, 1, 3, 5, 0, 2, 4, 6, 1, 3, 5, 0, 2, 4]
  | 8 => [3, 5, 7, 2, 4, 6, 1, 3, 5, 7, 2, 4, 6, 1, 3, 5, 7, 2, 4, 6, 1, 3, 5, 0, 2, 4, 6, 1, 3, 5, 0, 2, 4, 6, 1, 3, 5, 0, 2, 4]
  | _ => []

def triB (a b c x y z : ℕ) : Bool := isoB (z + 1) (b - a) x y (c - b) z

lemma triB_of_iso {a b c x y z : ℕ} (h1 : a < b) (h2 : b < c) (h : IsIso ((a : ℤ), (x : ℤ)) ((b : ℤ), (y : ℤ)) ((c : ℤ), (z : ℤ))) :
    triB a b c x y z = true := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_lt h1
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_lt h2
  obtain ⟨h3, h4⟩ := h
  simp only [cross] at h3
  simp only [d2] at h4
  simp only [triB, isoB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.blt_eq, Nat.beq_eq,
    show a + u + 1 - a = u + 1 by omega, show a + u + 1 + v + 1 - (a + u + 1) = v + 1 by omega]
  refine ⟨⟨by omega, ?_⟩, ?_⟩
  · cases h5 : Nat.beq ((u + 1) * z + (v + 1) * x) ((u + 1 + (v + 1)) * y)
    · rfl
    · refine absurd ?_ h3
      have h6 := Nat.eq_of_beq_eq_true h5
      zify at h6
      push_cast; linarith
  · zify
    rw [sq_cast, sq_cast, sq_cast]
    push_cast at h4
    rcases h4 with h4 | h4 | h4
    · exact Or.inl (Or.inr (by linarith))
    · exact Or.inl (Or.inl (by linarith))
    · exact Or.inr (by linarith)

def good (k : ℕ) (w : List ℕ) (L : ℕ) : Bool :=
  decide (∀ c < L, nth w c < k ∧ (∀ b < c, (b + 1 = c → nth w b ≠ nth w c) ∧ ∀ a < b, triB a b c (nth w a) (nth w b) (nth w c) = false))

lemma words_good : ∀ k < 9, 2 ≤ k → 1 ≤ len k ∧ good k (word k) (len k) = true := by decide +kernel

/-- `L_k` is the largest length of a word with one point per column and neighbouring columns in different rows. -/
theorem len_sharp {k : ℕ} (h2 : 2 ≤ k) (h8 : k ≤ 8) : Short k (len k) ∧ ¬ Short k (len k - 1) := by
  constructor
  · interval_cases k
    exacts [short_of_search s2, short_of_search s3, short_of_search s4, short_of_search s5, short_of_search s6, short_of_search s7, short_of_search s8]
  · obtain ⟨h1, hg⟩ := words_good k (by omega) h2
    have hg := of_decide_eq_true hg
    intro h
    obtain ⟨a, b, c, a1, a2, a3, a4⟩ := h (nth (word k)) (fun j hj => (hg j (by omega)).1) fun j hj => ((hg (j + 1) (by omega)).2 j (by omega)).1 rfl
    have := ((hg c (by omega)).2 b a2).2 a a1
    rw [triB_of_iso a1 a2 a4] at this
    exact absurd this (by decide)

/-- Paper B, Proposition 22 for `2 ≤ k ≤ 8`: every block with more than `L_k` columns lies in one row. -/
theorem runs {k C0 : ℕ} (h2 : 2 ≤ k) (h8 : k ≤ 8) (hC0 : Doubling (2 * (k * k) + 1) C0) (n : ℕ) (S : Finset Pt)
    (hSin : ∀ P ∈ S, InStrip n k P) (hS : IsoFree (S : Set Pt)) (hn : n ≤ #S) :
    ∃ t, Blocks.Div (S : Set Pt) (Blocks.num k C0) (Blocks.per k) n t ∧
      ∀ i < Blocks.num k C0, (len k : ℤ) < t (i + 1) - t i → ∃ y, ∀ x, t i < x → x ≤ t (i + 1) → (x, y) ∈ S :=
  runs_of_short (words_good k (by omega) h2).1 (len_sharp h2 h8).1 hC0 n S hSin hS hn

end Runs
end IsoStrip
