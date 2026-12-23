import IsoStrip.Three.Lower
import IsoStrip.Triangles.Types

/-!
# Three rows, odd `n`: `T(n,3) ≤ n + 1`

If `#S = n + 2`, every step of the potential argument of `ThreeRows.lean` is tight and the last
state has potential `0`. By induction on `L`, the first `L` columns of `S` follow one of finitely
many patterns: explicit words for `L ≤ 8` (`cdata`), and for `L ≥ 9` a head column, a run of one
column type and a tail of at most three columns (`sdata`, depending on the parity of `L`). Every
extension of a pattern that is not a pattern is excluded by a non-tight step, by an isosceles
triangle inside the last five columns, or (for even `L`) by the triangle `(1,y), (L+1,y), (L/2+1,y')`
with apex in the run. No pattern of odd length `L ≥ 3` has potential `0`.
-/

namespace IsoStrip
namespace Three

abbrev Pat := ℕ × ℕ × List ℕ

def patMask (P : Pat) (L x : ℕ) : ℕ :=
  if x = 1 then P.1 else if x + P.2.2.length ≤ L then P.2.1 else P.2.2.getD (x + P.2.2.length - L - 1) 0

def cm (P : Pat) (L k : ℕ) : ℕ := if k + 1 ≤ L then patMask P L (L - k) else 0

def cstate (P : Pat) (L : ℕ) : ℕ := cm P L 3 + 8 * cm P L 2 + 64 * cm P L 1 + 512 * cm P L 0

def cnext (L : ℕ) (P : Pat) (c : ℕ) : Pat := if L = 0 then (c, 0, []) else (P.1, P.2.1, P.2.2 ++ [c])

def sm (P : Pat) (k : ℕ) : ℕ :=
  if P.2.2.length ≤ k then P.2.1 else P.2.2.getD (P.2.2.length - k - 1) 0

def sstate (P : Pat) : ℕ := sm P 3 + 8 * sm P 2 + 64 * sm P 1 + 512 * sm P 0

def snext (P : Pat) (c : ℕ) : Pat :=
  if P.2.2 = [] ∧ c = P.2.1 then P else (P.1, P.2.1, P.2.2 ++ [c])

def absPt (p : ℕ) : Pt := (((p / 3 + 1 : ℕ) : ℤ), ((p % 3 : ℕ) : ℤ))

def hasPt (P : Pat) (L p : ℕ) : Bool := decide (p / 3 + 1 ≤ L) && (patMask P L (p / 3 + 1)).testBit (p % 3)

def cdata : ℕ → List (Pat × List ℕ)
  | 0 => [((0, 0, []), [1, 1, 1, 0, 1, 0, 0, 0])]
  | 1 => [((3, 0, []), [1, 1, 1, 3106, 0, 3106, 4130, 1]),
      ((5, 0, []), [1, 1, 1, 4162, 1, 0, 4162, 1]),
      ((6, 0, []), [1, 0, 1, 4163, 1, 5187, 4163, 1]),
      ((7, 0, []), [1, 3106, 4130, 1, 5187, 1, 1, 1])]
  | 2 => [((3, 0, [4]), [1, 1, 1, 6306, 0, 6306, 7330, 1]),
      ((5, 0, [5]), [0, 6210, 7234, 1, 8258, 1, 1, 1]),
      ((6, 0, [1]), [1, 0, 1, 7267, 1, 8291, 7267, 1])]
  | 3 => [((3, 0, [4, 4]), [1, 1, 1, 10402, 0, 9475, 10402, 1]),
      ((5, 0, [5, 0]), [0, 1, 1, 10306, 1, 9381, 10306, 1]),
      ((6, 0, [1, 1]), [1, 0, 1, 10340, 1, 11459, 11459, 1])]
  | 4 => [((3, 0, [4, 4, 4]), [0, 12546, 13571, 12546, 0, 12546, 13571, 1]),
      ((5, 0, [5, 0, 0]), [1, 1, 1, 1, 1, 0, 1, 13378]),
      ((6, 0, [1, 1, 1]), [0, 0, 13507, 13507, 14532, 14723, 13507, 1])]
  | 5 => [((3, 0, [4, 4, 4, 0]), [1, 1, 1, 1, 1, 1, 0, 17891]),
      ((3, 0, [4, 4, 4, 4]), [0, 0, 0, 0, 0, 17891, 17936, 1]),
      ((5, 0, [5, 0, 0, 5]), [1, 1, 1, 16450, 1, 0, 16450, 1]),
      ((6, 0, [1, 1, 1, 0]), [1, 1, 1, 0, 1, 1, 1, 17891]),
      ((6, 0, [1, 1, 1, 1]), [0, 0, 0, 16878, 0, 17891, 0, 1])]
  | 6 => [((3, 0, [4, 4, 4, 0, 6]), [1, 18786, 1, 18786, 1, 18786, 19811, 1]),
      ((3, 0, [4, 4, 4, 4, 0]), [1, 1, 1, 1, 1, 1, 19811, 18786]),
      ((3, 0, [4, 4, 4, 4, 1]), [1, 18786, 1, 18786, 1, 18786, 19811, 1]),
      ((3, 0, [4, 4, 4, 4, 2]), [1, 18786, 19811, 18786, 1, 18786, 19811, 1]),
      ((3, 0, [4, 4, 4, 4, 3]), [0, 18786, 19811, 1, 20976, 1, 1, 1]),
      ((3, 0, [4, 4, 4, 4, 4]), [0, 18786, 19811, 18786, 0, 18786, 19811, 1]),
      ((5, 0, [5, 0, 0, 5, 5]), [0, 18894, 19522, 1, 20942, 1, 1, 1]),
      ((6, 0, [1, 1, 1, 0, 3]), [1, 1, 1, 19747, 20772, 21059, 19747, 1]),
      ((6, 0, [1, 1, 1, 1, 0]), [1, 1, 1, 19747, 1, 1, 1, 19747]),
      ((6, 0, [1, 1, 1, 1, 1]), [0, 0, 19747, 19747, 20772, 21059, 19747, 1]),
      ((6, 0, [1, 1, 1, 1, 2]), [1, 1, 19747, 19747, 20772, 21059, 19747, 1]),
      ((6, 0, [1, 1, 1, 1, 4]), [1, 1, 1, 19747, 20772, 21059, 19747, 1]),
      ((6, 0, [1, 1, 1, 1, 6]), [0, 18958, 19747, 1, 20772, 1, 1, 1])]
  | 7 => [((3, 0, [4, 4, 4, 4, 3, 0]), [0, 0, 1, 23024, 24045, 24227, 24045, 1]),
      ((3, 0, [4, 4, 4, 4, 4, 0]), [1, 1, 1, 1, 1, 1, 0, 24227]),
      ((3, 0, [4, 4, 4, 4, 4, 4]), [0, 0, 0, 0, 0, 24227, 24278, 1]),
      ((5, 0, [5, 0, 0, 5, 5, 0]), [0, 1, 1, 22594, 1, 21957, 22594, 1]),
      ((6, 0, [1, 1, 1, 1, 1, 0]), [1, 1, 1, 0, 1, 1, 1, 24227]),
      ((6, 0, [1, 1, 1, 1, 1, 1]), [0, 0, 0, 23220, 0, 24227, 0, 1]),
      ((6, 0, [1, 1, 1, 1, 6, 0]), [0, 22027, 1, 22027, 0, 24227, 23086, 1])]
  | 8 => [((3, 0, [4, 4, 4, 4, 3, 0, 0]), [1, 1, 1, 25026, 1, 1, 26051, 25026]),
      ((3, 0, [4, 4, 4, 4, 3, 0, 1]), [1, 25026, 26051, 25026, 1, 25026, 26051, 1]),
      ((3, 0, [4, 4, 4, 4, 4, 0, 6]), [1, 25026, 1, 25026, 1, 25026, 26051, 1]),
      ((3, 0, [4, 4, 4, 4, 4, 4, 0]), [1, 1, 1, 1, 1, 1, 26051, 25026]),
      ((3, 0, [4, 4, 4, 4, 4, 4, 1]), [1, 25026, 1, 25026, 1, 25026, 26051, 1]),
      ((3, 0, [4, 4, 4, 4, 4, 4, 2]), [1, 25026, 26051, 25026, 1, 25026, 26051, 1]),
      ((3, 0, [4, 4, 4, 4, 4, 4, 3]), [0, 25026, 26051, 1, 27318, 1, 1, 1]),
      ((3, 0, [4, 4, 4, 4, 4, 4, 4]), [0, 25026, 26051, 25026, 0, 25026, 26051, 1]),
      ((5, 0, [5, 0, 0, 5, 5, 0, 0]), [1, 1, 1, 1, 1, 25026, 1, 25666]),
      ((6, 0, [1, 1, 1, 1, 1, 0, 3]), [1, 1, 1, 25987, 27012, 27395, 25987, 1]),
      ((6, 0, [1, 1, 1, 1, 1, 1, 0]), [1, 1, 1, 25987, 1, 1, 1, 25987]),
      ((6, 0, [1, 1, 1, 1, 1, 1, 1]), [0, 0, 25987, 25987, 27012, 27395, 25987, 1]),
      ((6, 0, [1, 1, 1, 1, 1, 1, 2]), [1, 1, 25987, 25987, 27012, 27395, 25987, 1]),
      ((6, 0, [1, 1, 1, 1, 1, 1, 4]), [1, 1, 1, 25987, 27012, 27395, 25987, 1]),
      ((6, 0, [1, 1, 1, 1, 1, 1, 6]), [0, 25300, 25987, 1, 27012, 1, 1, 1]),
      ((6, 0, [1, 1, 1, 1, 6, 0, 0]), [1, 1, 1, 25987, 1, 1, 25987, 25987]),
      ((6, 0, [1, 1, 1, 1, 6, 0, 4]), [1, 1, 25987, 25987, 27012, 27395, 25987, 1])]
  | _ => []

def sdata : ℕ → List (Pat × List ℕ)
  | 0 => [((3, 4, [3, 0, 0]), [1, 1, 1, 2, 1, 1, 2, 3783]),
      ((3, 4, [3, 0, 1]), [1, 2, 2, 3532, 1, 3735, 3735, 1]),
      ((3, 4, [0, 6]), [1, 2, 1, 3517, 1, 3773, 3517, 1]),
      ((3, 4, [0]), [1, 1, 1, 1, 1, 1, 2, 3787]),
      ((3, 4, [1]), [1, 2, 1, 3483, 1, 3739, 3483, 1]),
      ((3, 4, [2]), [1, 2, 2, 3533, 1, 3755, 3755, 1]),
      ((3, 4, [3]), [0, 3244, 3483, 1, 3739, 1, 1, 1]),
      ((3, 4, []), [0, 2, 2, 2, 0, 3787, 3806, 1]),
      ((6, 1, [6, 0, 0]), [1, 1, 1, 2, 1, 1, 2, 3783]),
      ((6, 1, [6, 0, 4]), [1, 1, 2, 3255, 2, 3255, 3806, 1]),
      ((6, 1, [0, 3]), [1, 1, 1, 3244, 2, 3244, 3500, 1]),
      ((6, 1, [0]), [1, 1, 1, 2, 1, 1, 1, 3785]),
      ((6, 1, [4]), [1, 1, 1, 3257, 2, 3257, 3513, 1]),
      ((6, 1, [2]), [1, 1, 2, 3241, 2, 3241, 3805, 1]),
      ((6, 1, [6]), [0, 3241, 3513, 1, 3773, 1, 1, 1]),
      ((6, 1, []), [0, 0, 2, 3532, 2, 3785, 2, 1])]
  | 1 => [((3, 4, [3, 0]), [0, 0, 1, 3432, 3685, 3685, 3685, 1]),
      ((3, 4, [0]), [1, 1, 1, 1, 1, 1, 0, 3787]),
      ((3, 4, []), [0, 0, 0, 0, 0, 3787, 3806, 1]),
      ((6, 1, [6, 0]), [0, 3187, 1, 3187, 0, 3187, 3462, 1]),
      ((6, 1, [0]), [1, 1, 1, 0, 1, 1, 1, 3785]),
      ((6, 1, []), [0, 0, 0, 3532, 0, 3785, 0, 1])]
  | _ => []

def cact (L : ℕ) (P : Pat) (c a : ℕ) : Bool :=
  if a = 0 then
    (if L + 1 ≤ 8 then (cdata (L + 1)).any (fun e => e.1 == cnext L P c)
     else (sdata 1).any (fun e => (List.range 9).all fun i =>
        patMask e.1 9 (i + 1) == patMask (cnext L P c) 9 (i + 1)))
  else if a = 1 then
    decide (popK c + phi (cstate (cnext L P c) (L + 1)) ≠ phi (cstate P L) + 1)
  else
    hasPt (cnext L P c) (L + 1) ((a - 2) % 32) && hasPt (cnext L P c) (L + 1) ((a - 2) / 32 % 32) &&
      hasPt (cnext L P c) (L + 1) ((a - 2) / 1024) &&
      decide (IsIso (absPt ((a - 2) % 32)) (absPt ((a - 2) / 32 % 32)) (absPt ((a - 2) / 1024)))

def sact (par : ℕ) (P : Pat) (c a : ℕ) : Bool :=
  decide (P.2.2.length ≤ 3) &&
  (if a = 0 then (sdata (1 - par)).any (fun e => e.1 == snext P c)
  else if a = 1 then decide (popK c + phi (sstate P / 8 + 512 * c) ≠ phi (sstate P) + 1)
  else if a = 2 then
    decide (par = 0) && (List.range 3).any (fun y => P.1.testBit y && c.testBit y &&
      (List.range 3).any (fun y' => y' != y && P.2.1.testBit y'))
  else
    present [sm P 3, sm P 2, sm P 1, sm P 0, c] ((a - 3) % 16) &&
      present [sm P 3, sm P 2, sm P 1, sm P 0, c] ((a - 3) / 16 % 16) &&
      present [sm P 3, sm P 2, sm P 1, sm P 0, c] ((a - 3) / 256) &&
      decide (IsIso (ptOf ((a - 3) % 16)) (ptOf ((a - 3) / 16 % 16)) (ptOf ((a - 3) / 256))))

theorem ccert : ((List.range 9).all fun L => (cdata L).all fun e =>
    (List.range 8).all fun c => cact L e.1 c (e.2.getD c 0)) = true := by
  decide +kernel

theorem scert : ((List.range 2).all fun par => (sdata par).all fun e =>
    (List.range 8).all fun c => sact par e.1 c (e.2.getD c 0)) = true := by
  decide +kernel

theorem ccomplete : ([3, 5, 7].all fun L => (cdata L).all fun e => phi (cstate e.1 L) != 0) = true := by
  decide +kernel

theorem scomplete : ((sdata 1).all fun e => phi (sstate e.1) != 0) = true := by
  decide +kernel

theorem cdata_zero : cdata 0 = [((0, 0, []), [1, 1, 1, 0, 1, 0, 0, 0])] := rfl

lemma patMask_snoc (h r : ℕ) (T : List ℕ) (c L x : ℕ) (hx : x ≤ L) :
    patMask (h, r, T ++ [c]) (L + 1) x = patMask (h, r, T) L x := by
  unfold patMask
  simp only [List.length_append, List.length_singleton]
  by_cases h1 : x = 1
  · simp [h1]
  by_cases h2 : x + T.length ≤ L
  · rw [if_neg h1, if_neg h1, if_pos (by omega), if_pos h2]
  · rw [if_neg h1, if_neg h1, if_neg (by omega), if_neg h2,
      show x + (T.length + 1) - (L + 1) - 1 = x + T.length - L - 1 by omega]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by omega)]

lemma patMask_snoc_last (h r : ℕ) (T : List ℕ) (c L : ℕ) (hL : 1 ≤ L) :
    patMask (h, r, T ++ [c]) (L + 1) (L + 1) = c := by
  unfold patMask
  simp only [List.length_append, List.length_singleton]
  rw [if_neg (by omega), if_neg (by omega),
    show L + 1 + (T.length + 1) - (L + 1) - 1 = T.length by omega]
  simp

lemma patMask_run (P : Pat) (L x : ℕ) (h1 : 2 ≤ x) (h2 : x + P.2.2.length ≤ L) :
    patMask P L x = P.2.1 := by
  unfold patMask; rw [if_neg (by omega), if_pos h2]

lemma patMask_sm (P : Pat) (L k : ℕ) (hk : k + 2 ≤ L) : patMask P L (L - k) = sm P k := by
  unfold patMask sm
  rw [if_neg (by omega)]
  by_cases h : P.2.2.length ≤ k
  · rw [if_pos (by omega), if_pos h]
  · rw [if_neg (by omega), if_neg h, show L - k + P.2.2.length - L - 1 = P.2.2.length - k - 1 by omega]

section
variable (S : Finset Pt)

def Match (P : Pat) (L : ℕ) : Prop :=
  ∀ x : ℕ, 1 ≤ x → x ≤ L → colMask S (x : ℤ) = patMask P L x

lemma match_cnext {P : Pat} {L : ℕ} (hM : Match S P L) :
    Match S (cnext L P (colMask S ((L : ℤ) + 1))) (L + 1) := by
  intro x hx1 hx
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · have : x = 1 := by omega
    subst this
    simp [cnext, patMask]
  · obtain ⟨h, r, T⟩ := P
    simp only [cnext, if_neg (show L ≠ 0 by omega)]
    rcases (show x ≤ L ∨ x = L + 1 by omega) with hx' | rfl
    · rw [patMask_snoc _ _ _ _ _ _ hx']; exact hM x hx1 hx'
    · rw [patMask_snoc_last _ _ _ _ _ hL]; push_cast; rfl

lemma match_snext {P : Pat} {L : ℕ} (hL : 1 ≤ L) (hM : Match S P L) :
    Match S (snext P (colMask S ((L : ℤ) + 1))) (L + 1) := by
  intro x hx1 hx
  obtain ⟨h, r, T⟩ := P
  unfold snext
  split_ifs with hc
  · obtain ⟨hT, hcr⟩ := hc
    simp only at hT hcr
    subst hT
    rcases (show x ≤ L ∨ x = L + 1 by omega) with hx' | rfl
    · rw [hM x hx1 hx']
      unfold patMask
      by_cases h1 : x = 1
      · simp [h1]
      · simp [h1, show x ≤ L by omega, show x ≤ L + 1 by omega]
    · unfold patMask
      simp only [List.length_nil, add_zero, le_refl, if_true, if_neg (show L + 1 ≠ 1 by omega)]
      push_cast; exact hcr
  · rcases (show x ≤ L ∨ x = L + 1 by omega) with hx' | rfl
    · rw [patMask_snoc _ _ _ _ _ _ hx']; exact hM x hx1 hx'
    · rw [patMask_snoc_last _ _ _ _ _ hL]; push_cast; rfl

variable {n : ℕ} (hstrip : ∀ P ∈ S, InStrip (n : ℤ) 3 P)
include hstrip

lemma cm_eq {P : Pat} {L : ℕ} (hM : Match S P L) (k : ℕ) :
    colMask S ((L : ℤ) - k) = cm P L k := by
  unfold cm
  split_ifs with hk
  · have := hM (L - k) (by omega) (by omega)
    rw [Nat.cast_sub (by omega)] at this
    exact this
  · exact colMask_out S hstrip (by omega)

lemma state_eq {P : Pat} {L : ℕ} (hM : Match S P L) : state S (L : ℤ) = cstate P L := by
  have h3 := cm_eq S hstrip hM 3; have h2 := cm_eq S hstrip hM 2
  have h1 := cm_eq S hstrip hM 1; have h0 := cm_eq S hstrip hM 0
  push_cast at h3 h2 h1 h0
  simp only [sub_zero] at h0
  unfold state cstate
  rw [h3, h2, h1, h0]

omit hstrip in
lemma cstate_sstate {P : Pat} {L : ℕ} (hL : 5 ≤ L) : cstate P L = sstate P := by
  unfold cstate sstate cm
  rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega),
    patMask_sm _ _ _ (by omega), patMask_sm _ _ _ (by omega), patMask_sm _ _ _ (by omega),
    patMask_sm _ _ _ (by omega)]

omit hstrip in
lemma hasPt_mem {Q : Pat} {M p : ℕ} (hM : Match S Q M) (hp : hasPt Q M p = true) : absPt p ∈ S := by
  unfold hasPt at hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨hle, hb⟩ := hp
  rw [← hM _ (by omega) hle] at hb
  exact (testBit_colMask S _ (Nat.mod_lt _ (by norm_num))).1 hb

omit hstrip in
lemma tight_all (hS : IsoFree (S : Set Pt)) (hstrip : ∀ P ∈ S, InStrip (n : ℤ) 3 P)
    (hcard : S.card = n + 2) :
    (∀ j < n, pop (colMask S ((j : ℤ) + 1)) + phi (state S ((j : ℤ) + 1)) = phi (state S (j : ℤ)) + 1) ∧
      phi (state S (n : ℤ)) = 0 := by
  let f : ℕ → ℕ := fun j => (∑ i ∈ Finset.range j, pop (colMask S ((i : ℤ) + 1))) + phi (state S (j : ℤ))
  have hup : ∀ j, f j ≤ 2 + j := fun j => sum_le S hS hstrip j
  have hstep : ∀ j, f (j + 1) ≤ f j + 1 := by
    intro j
    have := step S hS (j : ℤ)
    simp only [f, Finset.sum_range_succ]
    push_cast
    omega
  have hsum : (∑ i ∈ Finset.range n, pop (colMask S ((i : ℤ) + 1))) = n + 2 := by
    have := card_eq_sum S hstrip (by positivity)
    simp only [Int.toNat_natCast] at this
    omega
  have hfn : n + 2 ≤ f n := by simp only [f]; omega
  have hge : ∀ k, k ≤ n → n - k + 2 ≤ f (n - k) := by
    intro k
    induction k with
    | zero => intro _; simpa using hfn
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hstep (n - (k + 1))
      rw [show n - (k + 1) + 1 = n - k by omega] at h2
      omega
  have heq : ∀ j, j ≤ n → f j = j + 2 := by
    intro j hj
    have := hge (n - j) (by omega)
    rw [show n - (n - j) = j by omega] at this
    have := hup j
    omega
  refine ⟨fun j hj => ?_, ?_⟩
  · have h1 := heq (j + 1) (by omega)
    have h2 := heq j (by omega)
    simp only [f, Finset.sum_range_succ] at h1 h2
    push_cast at h1
    omega
  · have := heq n le_rfl
    simp only [f] at this
    omega

def Inv (L : ℕ) : Prop :=
  (L ≤ 8 ∧ ∃ e ∈ cdata L, Match S e.1 L) ∨ (9 ≤ L ∧ ∃ e ∈ sdata (L % 2), Match S e.1 L)

omit hstrip in
lemma inv_zero : Inv S 0 :=
  Or.inl ⟨le_of_lt (by norm_num), ((0, 0, []), [1, 1, 1, 0, 1, 0, 0, 0]), by simp [cdata_zero],
    fun x h1 h2 => absurd h2 (by omega)⟩

lemma inv_step (hS : IsoFree (S : Set Pt)) {L : ℕ} (hinv : Inv S L)
    (htight : pop (colMask S ((L : ℤ) + 1)) + phi (state S ((L : ℤ) + 1)) = phi (state S (L : ℤ)) + 1) :
    Inv S (L + 1) := by
  have hc8 := colMask_lt S ((L : ℤ) + 1)
  set c := colMask S ((L : ℤ) + 1) with hcdef
  rcases hinv with ⟨hL8, e, he, hM⟩ | ⟨hL9, e, he, hM⟩
  · have hcert := ccert
    simp only [List.all_eq_true, List.mem_range] at hcert
    have hact := hcert L (by omega) e he c hc8
    have hM' := match_cnext S hM
    rw [← hcdef] at hM'
    have hst1 : state S ((L : ℤ) + 1) = cstate (cnext L e.1 c) (L + 1) := by
      have := state_eq S hstrip hM'; push_cast at this; exact this
    have hst0 := state_eq S hstrip hM
    unfold cact at hact
    split_ifs at hact with ha0 hL' ha1
    · obtain ⟨e', he', heq⟩ := List.any_eq_true.1 hact
      rw [beq_iff_eq] at heq
      exact Or.inl ⟨hL', e', he', heq ▸ hM'⟩
    · obtain ⟨e', he', heq⟩ := List.any_eq_true.1 hact
      simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at heq
      refine Or.inr ⟨by omega, e', by rwa [show (L + 1) % 2 = 1 by omega], ?_⟩
      intro x hx1 hx
      have h1 := heq (x - 1) (by omega)
      rw [show x - 1 + 1 = x by omega] at h1
      have h2 := hM' x hx1 (by omega)
      rw [show L + 1 = 9 by omega] at h2 ⊢
      rw [h1, h2]
    · simp only [decide_eq_true_eq] at hact
      exfalso; apply hact
      rw [← hst1, ← hst0, popK_eq]; exact htight
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hact
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, hiso⟩ := hact
      exact absurd hiso (hS _ (hasPt_mem S hM' h1) _ (hasPt_mem S hM' h2) _
        (hasPt_mem S hM' h3))
  · have hpar : L % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have hcert := scert
    simp only [List.all_eq_true, List.mem_range] at hcert
    have hact := hcert (L % 2) hpar e he c hc8
    unfold sact at hact
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hact
    obtain ⟨hlen, hact⟩ := hact
    have hcol : ∀ k : ℕ, k ≤ 3 → colMask S ((L : ℤ) - k) = sm e.1 k := by
      intro k hk
      have := hM (L - k) (by omega) (by omega)
      rw [Nat.cast_sub (by omega), patMask_sm _ _ _ (by omega)] at this
      exact this
    have hst0 : state S (L : ℤ) = sstate e.1 := by
      rw [state_eq S hstrip hM, cstate_sstate (by omega)]
    split_ifs at hact with ha0 ha1 ha2
    · obtain ⟨e', he', heq⟩ := List.any_eq_true.1 hact
      rw [beq_iff_eq] at heq
      refine Or.inr ⟨by omega, e', by rwa [show (L + 1) % 2 = 1 - L % 2 by omega], ?_⟩
      rw [heq]; exact match_snext S (by omega) hM
    · simp only [decide_eq_true_eq] at hact
      exfalso; apply hact
      rw [← hst0, popK_eq]
      have := next_state S (L : ℤ)
      rw [← hcdef] at this
      rw [this]; exact htight
    · simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range,
        bne_iff_ne, ne_eq] at hact
      obtain ⟨hp0, y, hy, ⟨hh, hcy⟩, y', hy', hyy, hr⟩ := hact
      exfalso
      have hA : ((1 : ℤ), (y : ℤ)) ∈ S := by
        have := hM 1 le_rfl (by omega)
        rw [show patMask e.1 L 1 = e.1.1 by simp [patMask]] at this
        rw [← this] at hh
        exact (testBit_colMask S _ hy).1 hh
      have hB : (((L : ℤ) + 1), (y : ℤ)) ∈ S := (testBit_colMask S _ hy).1 hcy
      have hC : (((L / 2 + 1 : ℕ) : ℤ), (y' : ℤ)) ∈ S := by
        have := hM (L / 2 + 1) (by omega) (by omega)
        rw [patMask_run _ _ _ (by omega) (by omega)] at this
        rw [← this] at hr
        exact (testBit_colMask S _ hy').1 hr
      exact hS _ hA _ hB _ hC (types_I (by omega) (by push_cast; omega) (by exact_mod_cast hyy))
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hact
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, hiso⟩ := hact
      have hw : [colMask S ((L : ℤ) - 3), colMask S ((L : ℤ) - 2), colMask S ((L : ℤ) - 1),
          colMask S (L : ℤ), colMask S ((L : ℤ) + 1)] = [sm e.1 3, sm e.1 2, sm e.1 1, sm e.1 0, c] := by
        have h3' := hcol 3 (by norm_num); have h2' := hcol 2 (by norm_num)
        have h1' := hcol 1 (by norm_num); have h0' := hcol 0 (by norm_num)
        push_cast at h3' h2' h1' h0'
        simp only [sub_zero] at h0'
        rw [h3', h2', h1', h0']
      rw [← hw] at h1 h2 h3
      exact absurd ((isIso_translate _ _ _ _).2 hiso)
        (hS _ (present_mem S _ h1) _ (present_mem S _ h2) _ (present_mem S _ h3))

end

/-- `T(n,3) ≤ n + 1` for odd `n ≥ 3`. -/
theorem card_le_odd (n : ℕ) (hn : 3 ≤ n) (hodd : n % 2 = 1) (S : Finset Pt)
    (hstrip : ∀ P ∈ S, InStrip (n : ℤ) 3 P) (hS : IsoFree (S : Set Pt)) : S.card ≤ n + 1 := by
  by_contra hcon
  have hle := card_le (n : ℤ) (by positivity) S hstrip hS
  have hcard : S.card = n + 2 := by omega
  obtain ⟨htight, hend⟩ := tight_all S hS hstrip hcard
  have hinv : ∀ L, L ≤ n → Inv S L := by
    intro L
    induction L with
    | zero => intro _; exact inv_zero S
    | succ L ih => intro hL; exact inv_step S hstrip hS (ih (by omega)) (htight L (by omega))
  rcases hinv n le_rfl with ⟨hn8, e, he, hM⟩ | ⟨hn9, e, he, hM⟩
  · have hc := ccomplete
    simp only [List.all_eq_true, List.mem_cons, List.mem_nil_iff, or_false, bne_iff_ne,
      ne_eq, forall_eq_or_imp, forall_eq] at hc
    rw [state_eq S hstrip hM] at hend
    have : n = 3 ∨ n = 5 ∨ n = 7 := by omega
    rcases this with rfl | rfl | rfl
    · exact hc.1 e he hend
    · exact hc.2.1 e he hend
    · exact hc.2.2 e he hend
  · have hc := scomplete
    simp only [List.all_eq_true, bne_iff_ne, ne_eq] at hc
    rw [state_eq S hstrip hM, cstate_sstate (by omega)] at hend
    rw [hodd] at he
    exact hc e he hend

def five : Finset Pt := {(1, 0), (1, 1), (2, 2), (3, 2), (4, 2), (5, 2)}

lemma five_isoFree : IsoFree (five : Set Pt) := by
  intro A hA B hB C hC
  simp only [five, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hA hB hC
  rcases hA with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hC with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- `T(n,3) = n + 1` for odd `n ≥ 5`. -/
theorem wu_odd (n : ℕ) (hn : 5 ≤ n) (hodd : n % 2 = 1) :
    (∃ S : Finset Pt, (∀ P ∈ S, InStrip (n : ℤ) 3 P) ∧ IsoFree (S : Set Pt) ∧ S.card = n + 1) ∧
    ∀ S : Finset Pt, (∀ P ∈ S, InStrip (n : ℤ) 3 P) → IsoFree (S : Set Pt) → S.card ≤ n + 1 := by
  refine ⟨?_, fun S hs hf => card_le_odd n (by omega) hodd S hs hf⟩
  rcases (show n = 5 ∨ 7 ≤ n by omega) with rfl | h7
  · refine ⟨five, ?_, five_isoFree, by decide⟩
    intro P hP
    simp only [five, Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [InStrip]
  · have he : Even ((n : ℤ) - 1) := ⟨((n : ℤ) - 1) / 2, by omega⟩
    refine ⟨lowerSet ((n : ℤ) - 1), ?_, lowerSet_isoFree (by omega) he, ?_⟩
    · intro P hP
      have := lowerSet_strip (by omega) P hP
      simp only [InStrip] at this ⊢
      omega
    · have := lowerSet_card (n := (n : ℤ) - 1) (by omega)
      omega

/-- Wu's conjecture for three rows: for `n ≥ 5`, `T(n,3) = n + 2` for even `n` and `n + 1` for odd `n`. -/
theorem wu (n : ℕ) (hn : 5 ≤ n) :
    let t := if n % 2 = 0 then n + 2 else n + 1
    (∃ S : Finset Pt, (∀ P ∈ S, InStrip (n : ℤ) 3 P) ∧ IsoFree (S : Set Pt) ∧ S.card = t) ∧
    ∀ S : Finset Pt, (∀ P ∈ S, InStrip (n : ℤ) 3 P) → IsoFree (S : Set Pt) → S.card ≤ t := by
  intro t
  by_cases hpar : n % 2 = 0
  · simp only [t, if_pos hpar]
    have hev : Even (n : ℤ) := ⟨(n : ℤ) / 2, by omega⟩
    rcases (show n = 5 ∨ 6 ≤ n by omega) with rfl | h6
    · simp at hpar
    obtain ⟨⟨S, hs, hf, hc⟩, hup⟩ := wu_even (n : ℤ) (by omega) hev
    exact ⟨⟨S, hs, hf, by omega⟩, fun S hs hf => by have := hup S hs hf; omega⟩
  · simp only [t, if_neg hpar]
    exact wu_odd n hn (by omega)

end Three
end IsoStrip
