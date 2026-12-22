import IsoStrip.Four.Defs

namespace IsoStrip
namespace Four

theorem cB125 : blockOk 125 = true := by decide +kernel
theorem cB126 : blockOk 126 = true := by decide +kernel
theorem cB127 : blockOk 127 = true := by decide +kernel
theorem cB128 : blockOk 128 = true := by decide +kernel
theorem cB129 : blockOk 129 = true := by decide +kernel
theorem cB130 : blockOk 130 = true := by decide +kernel
theorem cB131 : blockOk 131 = true := by decide +kernel
theorem cB132 : blockOk 132 = true := by decide +kernel
theorem cB133 : blockOk 133 = true := by decide +kernel
theorem cB134 : blockOk 134 = true := by decide +kernel
theorem cB135 : blockOk 135 = true := by decide +kernel
theorem cB136 : blockOk 136 = true := by decide +kernel
theorem cB137 : blockOk 137 = true := by decide +kernel
theorem cB138 : blockOk 138 = true := by decide +kernel
theorem cB139 : blockOk 139 = true := by decide +kernel
theorem cB140 : blockOk 140 = true := by decide +kernel
theorem cB141 : blockOk 141 = true := by decide +kernel
theorem cB142 : blockOk 142 = true := by decide +kernel
theorem cB143 : blockOk 143 = true := by decide +kernel
theorem cB144 : blockOk 144 = true := by decide +kernel
theorem cB145 : blockOk 145 = true := by decide +kernel
theorem cB146 : blockOk 146 = true := by decide +kernel
theorem cB147 : blockOk 147 = true := by decide +kernel
theorem cB148 : blockOk 148 = true := by decide +kernel
theorem cB149 : blockOk 149 = true := by decide +kernel

theorem cert5 : ∀ b < 25, blockOk (25 * 5 + b) = true
  | 0, _ => cB125
  | 1, _ => cB126
  | 2, _ => cB127
  | 3, _ => cB128
  | 4, _ => cB129
  | 5, _ => cB130
  | 6, _ => cB131
  | 7, _ => cB132
  | 8, _ => cB133
  | 9, _ => cB134
  | 10, _ => cB135
  | 11, _ => cB136
  | 12, _ => cB137
  | 13, _ => cB138
  | 14, _ => cB139
  | 15, _ => cB140
  | 16, _ => cB141
  | 17, _ => cB142
  | 18, _ => cB143
  | 19, _ => cB144
  | 20, _ => cB145
  | 21, _ => cB146
  | 22, _ => cB147
  | 23, _ => cB148
  | 24, _ => cB149
  | _ + 25, h => absurd h (by omega)

end Four
end IsoStrip
