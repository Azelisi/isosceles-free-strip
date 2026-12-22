import IsoStrip.Four.Defs
import IsoStrip.Four.OddData

/-!
# Four rows: the finite search

`q` is the parity of `n`. A node is a prefix of `L` columns (`w`, last column first) with the index `i` of
its state, its slack `sl ≤ 1` and its age `ag`: `0`, or `L - c₀ + 1` for some `c₀ ≢ q` such that the first
`c₀` columns hold at most `c₀` points. `explore` checks all prefixes up to a given length. From `L = 36` on
every prefix has a shape `(H, r, s, T)`: the columns `H`, a run of `r`, a run of `s` (both of length `≥ 9`),
and the tail `T`; `shStep` checks that the list of shapes is closed under adding a column. A prefix of
length `L ≡ q`, `L ≥ lo` with `L + 2` points must satisfy the test `cp`.
-/

namespace IsoStrip
namespace Four

/-- Row `y ∈ c ∩ b` and row `y' ≠ y` of `m`. -/
def aK (c m b : ℕ) : Bool :=
  !(c &&& b == 0) && !(m == 0) && !((c &&& b == m) && (m == 1 || m == 2 || m == 4 || m == 8))

/-- `m`, `b` run over the columns at distances `j`, `2 j` from the new column `c`. -/
def al (c : ℕ) : List ℕ → List ℕ → Bool
  | m :: w, _ :: b :: v => aK c m b || al c w v
  | _, _ => false

/-- Triangles of extent `9` between the outer rows. -/
def sk (c : ℕ) (w : List ℕ) : Bool :=
  (c.testBit 0 && (w.getD 8 0).testBit 3 && ((w.getD 4 0).testBit 0 || (w.getD 3 0).testBit 3)) ||
    (c.testBit 3 && (w.getD 8 0).testBit 0 && ((w.getD 4 0).testBit 3 || (w.getD 3 0).testBit 0))

def near (w : List ℕ) (c : ℕ) : Bool := al c w w || sk c w

def nextAge (q ag L t : ℕ) : ℕ := if ag = 0 then (if L % 2 ≠ q ∧ 3 ≤ t then 1 else 0) else ag + 1

/-- One step to length `L`; `kill` excludes the column `c`, and `f` treats the new node. -/
def stepK (q lo i sl ag L c : ℕ) (kill cp : Bool) (f : ℕ → ℕ → ℕ → Bool) : Bool :=
  ent i c % 2 == 1 || (decide (popK c + phiI (ent i c / 2) < sl + phiI i) || (kill ||
    (decide (14 < nextAge q ag L (sl + phiI i + 1 - popK c)) ||
      ((!(L % 2 == q && decide (lo ≤ L) && sl + phiI i + 1 - popK c == 1) || cp) &&
        f (ent i c / 2) (sl + phiI i + 1 - popK c - phiI (ent i c / 2))
          (nextAge q ag L (sl + phiI i + 1 - popK c))))))

def fits (H : List ℕ) (r s : ℕ) (T w : List ℕ) : Bool :=
  (List.range 28).any fun a => decide (9 ≤ a) && decide (H.length + a + 9 + T.length ≤ 36) &&
    (List.range 36).all fun k => w.getD (35 - k) 0 ==
      if k < H.length then H.getD k 0 else if k < H.length + a then r
        else if k + T.length < 36 then s else T.getD (35 - k) 0

def leaf (D : List Sh) (w : List ℕ) (i sl ag : ℕ) : Bool :=
  D.any fun d => d.2.2.2.2.1 == i && (d.2.2.2.2.2.1 == sl && (d.2.2.2.2.2.2 == ag &&
    fits d.1 d.2.1 d.2.2.1 d.2.2.2.1 w))

def explore (q lo : ℕ) (cp : ℕ → List ℕ → Bool) (lf : List ℕ → ℕ → ℕ → ℕ → Bool) :
    ℕ → ℕ → List ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, w, i, sl, ag => lf w i sl ag
  | n + 1, L, w, i, sl, ag => (List.range 16).all fun c =>
      stepK q lo i sl ag (L + 1) c (near w c) (cp (L + 1) (c :: w))
        fun j sl' ag' => explore q lo cp lf n (L + 1) (c :: w) j sl' ag'

/-- A head column and the new column have a common row, and both runs contain another row. -/
def headK (H : List ℕ) (r s q c : ℕ) : Bool :=
  (List.range H.length).any fun k => k % 2 != q &&
    (List.range 4).any fun y => c.testBit y && (H.getD k 0).testBit y &&
      ((List.range 4).any fun y' => y' != y && r.testBit y') &&
      ((List.range 4).any fun y' => y' != y && s.testBit y')

/-- `p` is the parity of the new length. -/
def shKill (H : List ℕ) (r s : ℕ) (T : List ℕ) (p c : ℕ) : Bool :=
  near (T ++ List.replicate (if r = s then 18 else 9) s) c ||
    ((decide (H.length ≤ 18) && decide (T.length ≤ 17) && headK H r s p c) ||
      (decide (T.length ≤ 8) && aK c s r))

def shNext (H : List ℕ) (r s : ℕ) (T : List ℕ) (c : ℕ) : List ℕ × ℕ × ℕ × List ℕ :=
  if T = [] ∧ c = s then (H, r, s, [])
  else if r = s ∧ T = List.replicate 8 c then (H, r, c, [])
  else (H, r, s, c :: T)

/-- The new length is `≡ p` modulo `2` and at least `37`; `D` lists the shapes of these lengths. -/
def shStep (q : ℕ) (cps : List ℕ → ℕ → ℕ → List ℕ → ℕ → Bool) (D : List Sh) (p : ℕ) (d : Sh) : Bool :=
  (List.range 16).all fun c =>
    stepK q 14 d.2.2.2.2.1 d.2.2.2.2.2.1 d.2.2.2.2.2.2 (38 + p) c (shKill d.1 d.2.1 d.2.2.1 d.2.2.2.1 p c)
      (cps d.1 d.2.1 d.2.2.1 d.2.2.2.1 c)
      fun j sl' ag' => D.any fun d' => d'.2.2.2.2.1 == j && (d'.2.2.2.2.2.1 == sl' &&
        (d'.2.2.2.2.2.2 == ag' && decide ((d'.1, d'.2.1, d'.2.2.1, d'.2.2.2.1) =
          shNext d.1 d.2.1 d.2.2.1 d.2.2.2.1 c)))

end Four
end IsoStrip
