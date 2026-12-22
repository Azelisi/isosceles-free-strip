import IsoStrip.Four.Defs

namespace IsoStrip
namespace Four

theorem cB100 : blockOk 100 = true := by decide +kernel
theorem cB101 : blockOk 101 = true := by decide +kernel
theorem cB102 : blockOk 102 = true := by decide +kernel
theorem cB103 : blockOk 103 = true := by decide +kernel
theorem cB104 : blockOk 104 = true := by decide +kernel
theorem cB105 : blockOk 105 = true := by decide +kernel
theorem cB106 : blockOk 106 = true := by decide +kernel
theorem cB107 : blockOk 107 = true := by decide +kernel
theorem cB108 : blockOk 108 = true := by decide +kernel
theorem cB109 : blockOk 109 = true := by decide +kernel
theorem cB110 : blockOk 110 = true := by decide +kernel
theorem cB111 : blockOk 111 = true := by decide +kernel
theorem cB112 : blockOk 112 = true := by decide +kernel
theorem cB113 : blockOk 113 = true := by decide +kernel
theorem cB114 : blockOk 114 = true := by decide +kernel
theorem cB115 : blockOk 115 = true := by decide +kernel
theorem cB116 : blockOk 116 = true := by decide +kernel
theorem cB117 : blockOk 117 = true := by decide +kernel
theorem cB118 : blockOk 118 = true := by decide +kernel
theorem cB119 : blockOk 119 = true := by decide +kernel
theorem cB120 : blockOk 120 = true := by decide +kernel
theorem cB121 : blockOk 121 = true := by decide +kernel
theorem cB122 : blockOk 122 = true := by decide +kernel
theorem cB123 : blockOk 123 = true := by decide +kernel
theorem cB124 : blockOk 124 = true := by decide +kernel

theorem cert4 : ∀ b < 25, blockOk (25 * 4 + b) = true
  | 0, _ => cB100
  | 1, _ => cB101
  | 2, _ => cB102
  | 3, _ => cB103
  | 4, _ => cB104
  | 5, _ => cB105
  | 6, _ => cB106
  | 7, _ => cB107
  | 8, _ => cB108
  | 9, _ => cB109
  | 10, _ => cB110
  | 11, _ => cB111
  | 12, _ => cB112
  | 13, _ => cB113
  | 14, _ => cB114
  | 15, _ => cB115
  | 16, _ => cB116
  | 17, _ => cB117
  | 18, _ => cB118
  | 19, _ => cB119
  | 20, _ => cB120
  | 21, _ => cB121
  | 22, _ => cB122
  | 23, _ => cB123
  | 24, _ => cB124
  | _ + 25, h => absurd h (by omega)

end Four
end IsoStrip
