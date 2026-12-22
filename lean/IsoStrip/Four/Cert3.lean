import IsoStrip.Four.Defs

namespace IsoStrip
namespace Four

theorem cB75 : blockOk 75 = true := by decide +kernel
theorem cB76 : blockOk 76 = true := by decide +kernel
theorem cB77 : blockOk 77 = true := by decide +kernel
theorem cB78 : blockOk 78 = true := by decide +kernel
theorem cB79 : blockOk 79 = true := by decide +kernel
theorem cB80 : blockOk 80 = true := by decide +kernel
theorem cB81 : blockOk 81 = true := by decide +kernel
theorem cB82 : blockOk 82 = true := by decide +kernel
theorem cB83 : blockOk 83 = true := by decide +kernel
theorem cB84 : blockOk 84 = true := by decide +kernel
theorem cB85 : blockOk 85 = true := by decide +kernel
theorem cB86 : blockOk 86 = true := by decide +kernel
theorem cB87 : blockOk 87 = true := by decide +kernel
theorem cB88 : blockOk 88 = true := by decide +kernel
theorem cB89 : blockOk 89 = true := by decide +kernel
theorem cB90 : blockOk 90 = true := by decide +kernel
theorem cB91 : blockOk 91 = true := by decide +kernel
theorem cB92 : blockOk 92 = true := by decide +kernel
theorem cB93 : blockOk 93 = true := by decide +kernel
theorem cB94 : blockOk 94 = true := by decide +kernel
theorem cB95 : blockOk 95 = true := by decide +kernel
theorem cB96 : blockOk 96 = true := by decide +kernel
theorem cB97 : blockOk 97 = true := by decide +kernel
theorem cB98 : blockOk 98 = true := by decide +kernel
theorem cB99 : blockOk 99 = true := by decide +kernel

theorem cert3 : ∀ b < 25, blockOk (25 * 3 + b) = true
  | 0, _ => cB75
  | 1, _ => cB76
  | 2, _ => cB77
  | 3, _ => cB78
  | 4, _ => cB79
  | 5, _ => cB80
  | 6, _ => cB81
  | 7, _ => cB82
  | 8, _ => cB83
  | 9, _ => cB84
  | 10, _ => cB85
  | 11, _ => cB86
  | 12, _ => cB87
  | 13, _ => cB88
  | 14, _ => cB89
  | 15, _ => cB90
  | 16, _ => cB91
  | 17, _ => cB92
  | 18, _ => cB93
  | 19, _ => cB94
  | 20, _ => cB95
  | 21, _ => cB96
  | 22, _ => cB97
  | 23, _ => cB98
  | 24, _ => cB99
  | _ + 25, h => absurd h (by omega)

end Four
end IsoStrip
