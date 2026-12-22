import IsoStrip.Four.OddDefs
import IsoStrip.Four.EvenData

/-!
# Four rows, even `n`: the extremal words

A code `(h, r, s, h', a)` describes the word `h r^a s^b h'` with `b = n - 2 - a`. `codes n` lists the
`2 n + 16` extremal words (families F1-F6 with their reflections).
-/

namespace IsoStrip
namespace Four

abbrev Code := ℕ × ℕ × ℕ × ℕ × ℕ

def oneRun : List (ℕ × ℕ × ℕ) :=
  [(3, 4, 3), (3, 4, 9), (9, 4, 3), (9, 4, 9), (9, 2, 9), (9, 2, 12), (12, 2, 9), (12, 2, 12), (6, 1, 6), (6, 8, 6)]

def codes (n : ℕ) : List Code :=
  oneRun.map (fun t => (t.1, t.2.1, t.2.1, t.2.2, 0)) ++
  ((List.range 5).map (fun k => (3, 4, 8, 3, n - 6 - k)) ++ ((List.range 5).map (fun k => (12, 2, 1, 12, n - 6 - k)) ++
  ((List.range 5).map (fun k => (3, 8, 4, 3, k + 4)) ++ ((List.range 5).map (fun k => (12, 1, 2, 12, k + 4)) ++
  ((List.range (n - 7)).map (fun k => (9, 2, 4, 9, k + 3)) ++ (List.range (n - 7)).map (fun k => (9, 4, 2, 9, k + 3)))))))

lemma codes_length (n : ℕ) (hn : 7 ≤ n) : (codes n).length = 2 * n + 16 := by
  simp [codes, oneRun]; omega

/-- `w` (last column first) is one of the words of length `L`. -/
def cpW (L : ℕ) (w : List ℕ) : Bool :=
  (codes L).any fun d => w.getD (L - 1) 0 == d.1 && (w.getD 0 0 == d.2.2.2.1 &&
    (List.range L).all fun k => k == 0 || (k + 1 == L || w.getD (L - 1 - k) 0 == if k ≤ d.2.2.2.2 then d.2.1 else d.2.2.1))

/-- Two-run words with `a` columns `r` and `b` columns `s`. -/
def twoRun (h r s h' a b : ℕ) : Bool :=
  (((h, r, s, h') == (3, 4, 8, 3) || (h, r, s, h') == (12, 2, 1, 12)) && decide (4 ≤ b) && decide (b ≤ 8)) ||
  ((((h, r, s, h') == (3, 8, 4, 3) || (h, r, s, h') == (12, 1, 2, 12)) && decide (4 ≤ a) && decide (a ≤ 8)) ||
  (((h, r, s, h') == (9, 2, 4, 9) || (h, r, s, h') == (9, 4, 2, 9)) && decide (3 ≤ a) && decide (3 ≤ b)))

/-- The shape `(H, r, s, T)` followed by the column `c` is one of the words. -/
def cpSh (H : List ℕ) (r s : ℕ) (T : List ℕ) (c : ℕ) : Bool :=
  let h := H.getD 0 0
  if H.length = 1 ∧ T = [] then
    if r = s then oneRun.contains (h, r, c) else twoRun h r s c 9 9
  else if r = s ∧ H.length = 1 then T == List.replicate T.length (T.getD 0 0) && twoRun h r (T.getD 0 0) c 9 T.length
  else r == s && (T == [] && (H == h :: List.replicate (H.length - 1) (H.getD 1 0) &&
    twoRun h (H.getD 1 0) r c (H.length - 1) 9))

end Four
end IsoStrip
