import IsoStrip.Five.BaseDefs

/-!
# Five rows: the checks for `n ≥ 52`

`first_ok`: a far prefix reaches four equal columns of one point within 30 columns; its excess is then `1`
and it cannot face a set with excess `2` (`pairK`), or it is one of the 16 words `heads`.
`loc_ok`: from four equal columns with excess `1` the next such columns have excess `1` again.
`dep_ok`: the run of a word of `heads` can only be followed by an empty column and the same run.
-/

namespace IsoStrip
namespace Five

noncomputable section

def anyL {α : Type} (l : List α) (p : α → Bool) : Bool := List.rec false (fun a _ ih => cond (p a) true ih) l

/-- The words of length 22 with excess 2 and four equal last columns. -/
def heads : List ℕ := [
  209816620305445600134707317842184,
  294422074891727317376820723597840,
  294422074892022465282000076423696,
  294422074901467198247739366851088,
  294422075203698653151396660527632,
  294422084875105210068430058177040,
  304890415020331350343302764568840,
  304890415322562805246960058245384,
  836690288106696152125387143448642,
  1137123480360786520280105803122754,
  1137123480398565452143062964832322,
  1138432021666718719677422053131297,
  1138432022875644539292051227837473,
  1138432022913423471155008389547041,
  1138432022914604062775725800850465,
  1138432022914640956263873219953697]

/-- `(r, b, l)`: the run column `r`, the middle row `b` of a pair, and points `(column, row)` of the head. -/
def KL : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (16, 1, [(1, 0), (1, 1), (1, 2), (2, 3), (3, 3), (4, 3), (5, 3)]),
  (8, 1, [(1, 0), (1, 1), (1, 2), (2, 4), (3, 4), (4, 4), (5, 4), (6, 4)]),
  (8, 1, [(1, 0), (1, 2), (2, 0), (2, 2), (3, 4), (4, 4), (5, 4), (6, 4), (7, 4)]),
  (2, 3, [(1, 2), (1, 3), (1, 4), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0)]),
  (2, 3, [(1, 2), (1, 4), (2, 2), (2, 4), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0)]),
  (1, 3, [(1, 2), (1, 3), (1, 4), (2, 1), (3, 1), (4, 1), (5, 1)])]

def hasB (W a : ℕ) : Bool := Nat.beq (bitv W a) 1

/-- The reversed word `W` of length `L` cannot be the other end of a set with a head from `KL` and the same run. -/
def pairK (W L : ℕ) : Bool :=
  allL KL fun e => cond (Nat.beq e.1 (Nat.mod W 32))
    (cond (anyL (List.range 30) fun o => cond (Nat.ble (Nat.succ o) L) (hasB W (Nat.add (Nat.mul 5 o) e.2.1)) false) true
      (allL [0, 1] fun par => anyL e.2.2 fun q => anyL (List.range 30) fun o =>
        cond (hasB W (Nat.add (Nat.mul 5 o) q.2))
          (cond (Nat.beq (Nat.mod (Nat.add (Nat.add q.1 par) (Nat.add 1 (Nat.sub L o))) 2) 0)
            (cond (Nat.ble (Nat.succ o) L) (Nat.ble (Nat.add q.1 (Nat.add L o)) 59) false) false) false)) true

def leaf0 (L c W : ℕ) : Bool :=
  cond (Nat.ble 22 L) (cond (clean W) (cond (Nat.beq c (Nat.succ L)) (pairK W L)
    (cond (Nat.beq L 22) (cond (Nat.beq c 24) (anyL heads fun w => Nat.beq W w) false) false)) false) false

def PF (lo hi : ℕ) : Par :=
  ⟨far, fun L c W => cond (out lo hi L W) true (leaf0 L c W), fun L _ _ W => cond (Nat.ble 22 L) (clean W) false⟩

def chunkF (lo hi : ℕ) : Bool := go (PF lo hi) 30 0 0 1 0 0 0 0

def PL : Par := ⟨far, fun L c W => cond (Nat.beq c (Nat.succ L)) (clean W) false, fun _ _ _ W => clean W⟩

/-- `1 + 32 + ⋯ + 32 ^ 12` -/
def rep13 : ℕ := 1190112520884487201

def PD (r : ℕ) : Par :=
  ⟨far, fun L _ W => cond (Nat.beq L 23) (Nat.beq W (r * rep13 * 32 + r))
    (cond (Nat.beq L 27) (Nat.beq W (r * rep13 * 33554432 + r * 33825)) false), fun _ _ _ W => clean W⟩

/-- Rows excluded in the next nine columns by the head; `par` is the parity of the last column of the run. -/
def killX (l : List (ℕ × ℕ)) (par : ℕ) : ℕ :=
  orL l fun q => orL (List.range 9) fun d =>
    cond (Nat.beq (Nat.mod (q.1 + par + 1 + d) 2) 0) (Nat.pow 2 (5 * d + q.2)) 0

set_option maxRecDepth 100000

theorem loc_ok : allL [1, 2, 4, 8, 16] (fun r => go PL 14 22 23 1 (r * 33825) 0 r 0) = true := by decide +kernel

theorem dep_ok : allL KL (fun e => allL [0, 1] fun par =>
    go (PD e.1) 9 22 24 1 (e.1 * rep13) (killX e.2.2 par) 0 (Nat.pow 2 e.2.1)) = true := by decide +kernel

end

end Five
end IsoStrip
