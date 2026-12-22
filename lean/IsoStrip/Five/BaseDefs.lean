import IsoStrip.Five.Defs

/-! # Five rows: the base search for `n ≤ 51`, split by the first 18 columns -/

namespace IsoStrip
namespace Five

noncomputable section

/-- Outside the range `lo, …, hi` of 18-column words. -/
def out (lo hi L W : ℕ) : Bool :=
  cond (Nat.ble L 18)
    (cond (Nat.ble (Nat.div lo (Nat.pow 32 (Nat.sub 18 L))) W)
      (cond (Nat.ble W (Nat.div hi (Nat.pow 32 (Nat.sub 18 L)))) false true) true) false

def PB (lo hi : ℕ) : Par :=
  ⟨bprof, fun L _ W => out lo hi L W, fun L _ F _ => cond (dj F (Nat.pow 2 L)) false true⟩

def chunk (lo hi : ℕ) : Bool := go (PB lo hi) 52 0 0 4503599627370494 0 0 0 0

end

end Five
end IsoStrip
