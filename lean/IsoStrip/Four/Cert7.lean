import IsoStrip.Four.Defs

namespace IsoStrip
namespace Four

theorem cB175 : blockOk 175 = true := by decide +kernel
theorem cB176 : blockOk 176 = true := by decide +kernel
theorem cB177 : blockOk 177 = true := by decide +kernel
theorem cB178 : blockOk 178 = true := by decide +kernel
theorem cB179 : blockOk 179 = true := by decide +kernel
theorem cB180 : blockOk 180 = true := by decide +kernel
theorem cB181 : blockOk 181 = true := by decide +kernel
theorem cB182 : blockOk 182 = true := by decide +kernel
theorem cB183 : blockOk 183 = true := by decide +kernel
theorem cB184 : blockOk 184 = true := by decide +kernel
theorem cB185 : blockOk 185 = true := by decide +kernel
theorem cB186 : blockOk 186 = true := by decide +kernel
theorem cB187 : blockOk 187 = true := by decide +kernel
theorem cB188 : blockOk 188 = true := by decide +kernel
theorem cB189 : blockOk 189 = true := by decide +kernel
theorem cB190 : blockOk 190 = true := by decide +kernel
theorem cB191 : blockOk 191 = true := by decide +kernel
theorem cB192 : blockOk 192 = true := by decide +kernel
theorem cB193 : blockOk 193 = true := by decide +kernel
theorem cB194 : blockOk 194 = true := by decide +kernel
theorem cB195 : blockOk 195 = true := by decide +kernel
theorem cB196 : blockOk 196 = true := by decide +kernel
theorem cB197 : blockOk 197 = true := by decide +kernel
theorem cB198 : blockOk 198 = true := by decide +kernel
theorem cB199 : blockOk 199 = true := by decide +kernel

theorem cert7 : ∀ b < 25, blockOk (25 * 7 + b) = true
  | 0, _ => cB175
  | 1, _ => cB176
  | 2, _ => cB177
  | 3, _ => cB178
  | 4, _ => cB179
  | 5, _ => cB180
  | 6, _ => cB181
  | 7, _ => cB182
  | 8, _ => cB183
  | 9, _ => cB184
  | 10, _ => cB185
  | 11, _ => cB186
  | 12, _ => cB187
  | 13, _ => cB188
  | 14, _ => cB189
  | 15, _ => cB190
  | 16, _ => cB191
  | 17, _ => cB192
  | 18, _ => cB193
  | 19, _ => cB194
  | 20, _ => cB195
  | 21, _ => cB196
  | 22, _ => cB197
  | 23, _ => cB198
  | 24, _ => cB199
  | _ + 25, h => absurd h (by omega)

end Four
end IsoStrip
