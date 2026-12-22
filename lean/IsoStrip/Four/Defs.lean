import IsoStrip.Basic
import IsoStrip.Four.Data

/-!
# Four rows: the certificate checked by the kernel

A column is the bitmask of its four rows. A state (`key`, 28 bits) holds the last six columns
(oldest in the low bits) and four flags recording whether some column that has left the window
contains row `1`, rows `0, 2`, row `2`, or rows `1, 3`. Record `i` of `blocks` holds the key of
state `i`, its potential `phiI i ≤ 3` and, for each column `c`, an entry `ent i c`: either `2 j`,
where state `j` follows `i` after `c` and `|c| + φ(j) ≤ φ(i) + 1`, or `2 w + 1`, where `w` encodes
an isosceles triangle created by `c` (a flag and two points of `c`, or three points of the window).
-/

namespace IsoStrip
namespace Four

def rec (i : ℕ) : ℕ := (blocks.getD (i / 256) 0 >>> (318 * (i % 256))) % 2 ^ 318

def key (i : ℕ) : ℕ := rec i % 2 ^ 28

def phiI (i : ℕ) : ℕ := rec i / 2 ^ 28 % 4

def ent (i c : ℕ) : ℕ := rec i / 2 ^ (30 + 18 * c) % 2 ^ 18

def popK (m : ℕ) : ℕ :=
  (if m.testBit 0 then 1 else 0) + (if m.testBit 1 then 1 else 0) + (if m.testBit 2 then 1 else 0) +
    (if m.testBit 3 then 1 else 0)

/-- The column features recorded by the flags. -/
def g (j m : ℕ) : ℕ :=
  match j with
  | 0 => if m.testBit 1 then 1 else 0
  | 1 => if m.testBit 0 && m.testBit 2 then 1 else 0
  | 2 => if m.testBit 2 then 1 else 0
  | _ => if m.testBit 1 && m.testBit 3 then 1 else 0

def nextKey (k c : ℕ) : ℕ :=
  k % 2 ^ 24 / 16 + 2 ^ 20 * c +
    2 ^ 24 * (max (k / 2 ^ 24 % 2) (g 0 (k % 16)) + 2 * max (k / 2 ^ 25 % 2) (g 1 (k % 16)) +
      4 * max (k / 2 ^ 26 % 2) (g 2 (k % 16)) + 8 * max (k / 2 ^ 27 % 2) (g 3 (k % 16)))

def digits (k : ℕ) : List ℕ :=
  [k % 16, k / 16 % 16, k / 256 % 16, k / 4096 % 16, k / 65536 % 16, k / 1048576 % 16]

def ptOf (p : ℕ) : Pt := (((p / 4 : ℕ) : ℤ), ((p % 4 : ℕ) : ℤ))

def present (w : List ℕ) (p : ℕ) : Bool := (w.getD (p / 4) 0).testBit (p % 4)

def flagKill (k c w : ℕ) : Bool :=
  match w with
  | 0 => k / 2 ^ 24 % 2 == 1 && c.testBit 0 && c.testBit 2
  | 1 => k / 2 ^ 25 % 2 == 1 && c.testBit 1
  | 2 => k / 2 ^ 26 % 2 == 1 && c.testBit 1 && c.testBit 3
  | _ => k / 2 ^ 27 % 2 == 1 && c.testBit 2

def sqd (a b : ℕ) : ℕ := (a - b + (b - a)) * (a - b + (b - a))

def dN (a b : ℕ) : ℕ := sqd (a / 4) (b / 4) + sqd (a % 4) (b % 4)

/-- `isoN a b c` decides `IsIso (ptOf a) (ptOf b) (ptOf c)` in natural-number arithmetic. -/
def isoN (a b c : ℕ) : Bool :=
  !(b / 4 * (c % 4) + c / 4 * (a % 4) + a / 4 * (b % 4) ==
      c / 4 * (b % 4) + a / 4 * (c % 4) + b / 4 * (a % 4)) &&
    (dN a b == dN a c || dN b a == dN b c || dN c a == dN c b)

lemma sqd_eq (a b : ℕ) : ((sqd a b : ℕ) : ℤ) = ((a : ℤ) - b) ^ 2 := by
  unfold sqd; rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h]; push_cast [h]; ring
  · rw [Nat.sub_eq_zero_of_le h]; push_cast [h]; ring

lemma dN_eq (a b : ℕ) : ((dN a b : ℕ) : ℤ) = d2 (ptOf a) (ptOf b) := by
  simp only [dN, d2, ptOf]; push_cast [sqd_eq]; ring

lemma isoN_iff (a b c : ℕ) : isoN a b c = true ↔ IsIso (ptOf a) (ptOf b) (ptOf c) := by
  have hc : cross (ptOf a) (ptOf b) (ptOf c) =
      ((b / 4 * (c % 4) + c / 4 * (a % 4) + a / 4 * (b % 4) : ℕ) : ℤ) -
        ((c / 4 * (b % 4) + a / 4 * (c % 4) + b / 4 * (a % 4) : ℕ) : ℤ) := by
    simp only [cross, ptOf]; push_cast; ring
  simp only [isoN, IsIso, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, Bool.or_eq_true,
    beq_iff_eq, hc, ← dN_eq, Nat.cast_inj, ne_eq, sub_eq_zero, or_assoc]

def triN (k c v : ℕ) : Bool :=
  present (digits k ++ [c]) (v % 32) && present (digits k ++ [c]) (v / 32 % 32) &&
    present (digits k ++ [c]) (v / 1024) && isoN (v % 32) (v / 32 % 32) (v / 1024)

def okI (i c : ℕ) : Bool :=
  if ent i c % 2 = 0 then
    decide (ent i c / 2 < NSTATES) && key (ent i c / 2) == nextKey (key i) c &&
      decide (popK c + phiI (ent i c / 2) ≤ phiI i + 1)
  else if ent i c / 2 < 4 then flagKill (key i) c (ent i c / 2) else triN (key i) c (ent i c / 2 - 4)

def blockOk (b : ℕ) : Bool :=
  (List.range 256).all fun t => !decide (256 * b + t < NSTATES) || (List.range 16).all fun c => okI (256 * b + t) c

end Four
end IsoStrip
