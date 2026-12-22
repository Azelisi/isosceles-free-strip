import IsoStrip.Four.Defs

namespace IsoStrip
namespace Four

theorem cB0 : blockOk 0 = true := by decide +kernel
theorem cB1 : blockOk 1 = true := by decide +kernel
theorem cB2 : blockOk 2 = true := by decide +kernel
theorem cB3 : blockOk 3 = true := by decide +kernel
theorem cB4 : blockOk 4 = true := by decide +kernel
theorem cB5 : blockOk 5 = true := by decide +kernel
theorem cB6 : blockOk 6 = true := by decide +kernel
theorem cB7 : blockOk 7 = true := by decide +kernel
theorem cB8 : blockOk 8 = true := by decide +kernel
theorem cB9 : blockOk 9 = true := by decide +kernel
theorem cB10 : blockOk 10 = true := by decide +kernel
theorem cB11 : blockOk 11 = true := by decide +kernel
theorem cB12 : blockOk 12 = true := by decide +kernel
theorem cB13 : blockOk 13 = true := by decide +kernel
theorem cB14 : blockOk 14 = true := by decide +kernel
theorem cB15 : blockOk 15 = true := by decide +kernel
theorem cB16 : blockOk 16 = true := by decide +kernel
theorem cB17 : blockOk 17 = true := by decide +kernel
theorem cB18 : blockOk 18 = true := by decide +kernel
theorem cB19 : blockOk 19 = true := by decide +kernel
theorem cB20 : blockOk 20 = true := by decide +kernel
theorem cB21 : blockOk 21 = true := by decide +kernel
theorem cB22 : blockOk 22 = true := by decide +kernel
theorem cB23 : blockOk 23 = true := by decide +kernel
theorem cB24 : blockOk 24 = true := by decide +kernel

theorem cert0 : ∀ b < 25, blockOk (25 * 0 + b) = true
  | 0, _ => cB0
  | 1, _ => cB1
  | 2, _ => cB2
  | 3, _ => cB3
  | 4, _ => cB4
  | 5, _ => cB5
  | 6, _ => cB6
  | 7, _ => cB7
  | 8, _ => cB8
  | 9, _ => cB9
  | 10, _ => cB10
  | 11, _ => cB11
  | 12, _ => cB12
  | 13, _ => cB13
  | 14, _ => cB14
  | 15, _ => cB15
  | 16, _ => cB16
  | 17, _ => cB17
  | 18, _ => cB18
  | 19, _ => cB19
  | 20, _ => cB20
  | 21, _ => cB21
  | 22, _ => cB22
  | 23, _ => cB23
  | 24, _ => cB24
  | _ + 25, h => absurd h (by omega)

end Four
end IsoStrip
