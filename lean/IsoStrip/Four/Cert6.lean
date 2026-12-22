import IsoStrip.Four.Defs

namespace IsoStrip
namespace Four

theorem cB150 : blockOk 150 = true := by decide +kernel
theorem cB151 : blockOk 151 = true := by decide +kernel
theorem cB152 : blockOk 152 = true := by decide +kernel
theorem cB153 : blockOk 153 = true := by decide +kernel
theorem cB154 : blockOk 154 = true := by decide +kernel
theorem cB155 : blockOk 155 = true := by decide +kernel
theorem cB156 : blockOk 156 = true := by decide +kernel
theorem cB157 : blockOk 157 = true := by decide +kernel
theorem cB158 : blockOk 158 = true := by decide +kernel
theorem cB159 : blockOk 159 = true := by decide +kernel
theorem cB160 : blockOk 160 = true := by decide +kernel
theorem cB161 : blockOk 161 = true := by decide +kernel
theorem cB162 : blockOk 162 = true := by decide +kernel
theorem cB163 : blockOk 163 = true := by decide +kernel
theorem cB164 : blockOk 164 = true := by decide +kernel
theorem cB165 : blockOk 165 = true := by decide +kernel
theorem cB166 : blockOk 166 = true := by decide +kernel
theorem cB167 : blockOk 167 = true := by decide +kernel
theorem cB168 : blockOk 168 = true := by decide +kernel
theorem cB169 : blockOk 169 = true := by decide +kernel
theorem cB170 : blockOk 170 = true := by decide +kernel
theorem cB171 : blockOk 171 = true := by decide +kernel
theorem cB172 : blockOk 172 = true := by decide +kernel
theorem cB173 : blockOk 173 = true := by decide +kernel
theorem cB174 : blockOk 174 = true := by decide +kernel

theorem cert6 : ∀ b < 25, blockOk (25 * 6 + b) = true
  | 0, _ => cB150
  | 1, _ => cB151
  | 2, _ => cB152
  | 3, _ => cB153
  | 4, _ => cB154
  | 5, _ => cB155
  | 6, _ => cB156
  | 7, _ => cB157
  | 8, _ => cB158
  | 9, _ => cB159
  | 10, _ => cB160
  | 11, _ => cB161
  | 12, _ => cB162
  | 13, _ => cB163
  | 14, _ => cB164
  | 15, _ => cB165
  | 16, _ => cB166
  | 17, _ => cB167
  | 18, _ => cB168
  | 19, _ => cB169
  | 20, _ => cB170
  | 21, _ => cB171
  | 22, _ => cB172
  | 23, _ => cB173
  | 24, _ => cB174
  | _ + 25, h => absurd h (by omega)

end Four
end IsoStrip
