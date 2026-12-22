import IsoStrip.Four.Defs

namespace IsoStrip
namespace Four

theorem cB50 : blockOk 50 = true := by decide +kernel
theorem cB51 : blockOk 51 = true := by decide +kernel
theorem cB52 : blockOk 52 = true := by decide +kernel
theorem cB53 : blockOk 53 = true := by decide +kernel
theorem cB54 : blockOk 54 = true := by decide +kernel
theorem cB55 : blockOk 55 = true := by decide +kernel
theorem cB56 : blockOk 56 = true := by decide +kernel
theorem cB57 : blockOk 57 = true := by decide +kernel
theorem cB58 : blockOk 58 = true := by decide +kernel
theorem cB59 : blockOk 59 = true := by decide +kernel
theorem cB60 : blockOk 60 = true := by decide +kernel
theorem cB61 : blockOk 61 = true := by decide +kernel
theorem cB62 : blockOk 62 = true := by decide +kernel
theorem cB63 : blockOk 63 = true := by decide +kernel
theorem cB64 : blockOk 64 = true := by decide +kernel
theorem cB65 : blockOk 65 = true := by decide +kernel
theorem cB66 : blockOk 66 = true := by decide +kernel
theorem cB67 : blockOk 67 = true := by decide +kernel
theorem cB68 : blockOk 68 = true := by decide +kernel
theorem cB69 : blockOk 69 = true := by decide +kernel
theorem cB70 : blockOk 70 = true := by decide +kernel
theorem cB71 : blockOk 71 = true := by decide +kernel
theorem cB72 : blockOk 72 = true := by decide +kernel
theorem cB73 : blockOk 73 = true := by decide +kernel
theorem cB74 : blockOk 74 = true := by decide +kernel

theorem cert2 : ∀ b < 25, blockOk (25 * 2 + b) = true
  | 0, _ => cB50
  | 1, _ => cB51
  | 2, _ => cB52
  | 3, _ => cB53
  | 4, _ => cB54
  | 5, _ => cB55
  | 6, _ => cB56
  | 7, _ => cB57
  | 8, _ => cB58
  | 9, _ => cB59
  | 10, _ => cB60
  | 11, _ => cB61
  | 12, _ => cB62
  | 13, _ => cB63
  | 14, _ => cB64
  | 15, _ => cB65
  | 16, _ => cB66
  | 17, _ => cB67
  | 18, _ => cB68
  | 19, _ => cB69
  | 20, _ => cB70
  | 21, _ => cB71
  | 22, _ => cB72
  | 23, _ => cB73
  | 24, _ => cB74
  | _ + 25, h => absurd h (by omega)

end Four
end IsoStrip
