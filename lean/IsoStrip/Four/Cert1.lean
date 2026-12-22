import IsoStrip.Four.Defs

namespace IsoStrip
namespace Four

theorem cB25 : blockOk 25 = true := by decide +kernel
theorem cB26 : blockOk 26 = true := by decide +kernel
theorem cB27 : blockOk 27 = true := by decide +kernel
theorem cB28 : blockOk 28 = true := by decide +kernel
theorem cB29 : blockOk 29 = true := by decide +kernel
theorem cB30 : blockOk 30 = true := by decide +kernel
theorem cB31 : blockOk 31 = true := by decide +kernel
theorem cB32 : blockOk 32 = true := by decide +kernel
theorem cB33 : blockOk 33 = true := by decide +kernel
theorem cB34 : blockOk 34 = true := by decide +kernel
theorem cB35 : blockOk 35 = true := by decide +kernel
theorem cB36 : blockOk 36 = true := by decide +kernel
theorem cB37 : blockOk 37 = true := by decide +kernel
theorem cB38 : blockOk 38 = true := by decide +kernel
theorem cB39 : blockOk 39 = true := by decide +kernel
theorem cB40 : blockOk 40 = true := by decide +kernel
theorem cB41 : blockOk 41 = true := by decide +kernel
theorem cB42 : blockOk 42 = true := by decide +kernel
theorem cB43 : blockOk 43 = true := by decide +kernel
theorem cB44 : blockOk 44 = true := by decide +kernel
theorem cB45 : blockOk 45 = true := by decide +kernel
theorem cB46 : blockOk 46 = true := by decide +kernel
theorem cB47 : blockOk 47 = true := by decide +kernel
theorem cB48 : blockOk 48 = true := by decide +kernel
theorem cB49 : blockOk 49 = true := by decide +kernel

theorem cert1 : ∀ b < 25, blockOk (25 * 1 + b) = true
  | 0, _ => cB25
  | 1, _ => cB26
  | 2, _ => cB27
  | 3, _ => cB28
  | 4, _ => cB29
  | 5, _ => cB30
  | 6, _ => cB31
  | 7, _ => cB32
  | 8, _ => cB33
  | 9, _ => cB34
  | 10, _ => cB35
  | 11, _ => cB36
  | 12, _ => cB37
  | 13, _ => cB38
  | 14, _ => cB39
  | 15, _ => cB40
  | 16, _ => cB41
  | 17, _ => cB42
  | 18, _ => cB43
  | 19, _ => cB44
  | 20, _ => cB45
  | 21, _ => cB46
  | 22, _ => cB47
  | 23, _ => cB48
  | 24, _ => cB49
  | _ + 25, h => absurd h (by omega)

end Four
end IsoStrip
