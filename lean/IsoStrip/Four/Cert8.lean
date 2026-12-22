import IsoStrip.Four.Defs

namespace IsoStrip
namespace Four

theorem cB200 : blockOk 200 = true := by decide +kernel
theorem cB201 : blockOk 201 = true := by decide +kernel
theorem cB202 : blockOk 202 = true := by decide +kernel
theorem cB203 : blockOk 203 = true := by decide +kernel
theorem cB204 : blockOk 204 = true := by decide +kernel
theorem cB205 : blockOk 205 = true := by decide +kernel
theorem cB206 : blockOk 206 = true := by decide +kernel
theorem cB207 : blockOk 207 = true := by decide +kernel
theorem cB208 : blockOk 208 = true := by decide +kernel
theorem cB209 : blockOk 209 = true := by decide +kernel
theorem cB210 : blockOk 210 = true := by decide +kernel
theorem cB211 : blockOk 211 = true := by decide +kernel
theorem cB212 : blockOk 212 = true := by decide +kernel
theorem cB213 : blockOk 213 = true := by decide +kernel
theorem cB214 : blockOk 214 = true := by decide +kernel
theorem cB215 : blockOk 215 = true := by decide +kernel
theorem cB216 : blockOk 216 = true := by decide +kernel
theorem cB217 : blockOk 217 = true := by decide +kernel
theorem cB218 : blockOk 218 = true := by decide +kernel
theorem cB219 : blockOk 219 = true := by decide +kernel
theorem cB220 : blockOk 220 = true := by decide +kernel
theorem cB221 : blockOk 221 = true := by decide +kernel
theorem cB222 : blockOk 222 = true := by decide +kernel
theorem cB223 : blockOk 223 = true := by decide +kernel
theorem cB224 : blockOk 224 = true := by decide +kernel

theorem cert8 : ∀ b < 25, blockOk (25 * 8 + b) = true
  | 0, _ => cB200
  | 1, _ => cB201
  | 2, _ => cB202
  | 3, _ => cB203
  | 4, _ => cB204
  | 5, _ => cB205
  | 6, _ => cB206
  | 7, _ => cB207
  | 8, _ => cB208
  | 9, _ => cB209
  | 10, _ => cB210
  | 11, _ => cB211
  | 12, _ => cB212
  | 13, _ => cB213
  | 14, _ => cB214
  | 15, _ => cB215
  | 16, _ => cB216
  | 17, _ => cB217
  | 18, _ => cB218
  | 19, _ => cB219
  | 20, _ => cB220
  | 21, _ => cB221
  | 22, _ => cB222
  | 23, _ => cB223
  | 24, _ => cB224
  | _ + 25, h => absurd h (by omega)

end Four
end IsoStrip
