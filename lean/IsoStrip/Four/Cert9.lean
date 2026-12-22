import IsoStrip.Four.Defs

namespace IsoStrip
namespace Four

theorem cB225 : blockOk 225 = true := by decide +kernel
theorem cB226 : blockOk 226 = true := by decide +kernel
theorem cB227 : blockOk 227 = true := by decide +kernel
theorem cB228 : blockOk 228 = true := by decide +kernel
theorem cB229 : blockOk 229 = true := by decide +kernel
theorem cB230 : blockOk 230 = true := by decide +kernel
theorem cB231 : blockOk 231 = true := by decide +kernel
theorem cB232 : blockOk 232 = true := by decide +kernel
theorem cB233 : blockOk 233 = true := by decide +kernel
theorem cB234 : blockOk 234 = true := by decide +kernel
theorem cB235 : blockOk 235 = true := by decide +kernel
theorem cB236 : blockOk 236 = true := by decide +kernel
theorem cB237 : blockOk 237 = true := by decide +kernel
theorem cB238 : blockOk 238 = true := by decide +kernel
theorem cB239 : blockOk 239 = true := by decide +kernel
theorem cB240 : blockOk 240 = true := by decide +kernel
theorem cB241 : blockOk 241 = true := by decide +kernel
theorem cB242 : blockOk 242 = true := by decide +kernel
theorem cB243 : blockOk 243 = true := by decide +kernel
theorem cB244 : blockOk 244 = true := by decide +kernel
theorem cB245 : blockOk 245 = true := by decide +kernel
theorem cB246 : blockOk 246 = true := by decide +kernel
theorem cB247 : blockOk 247 = true := by decide +kernel
theorem cB248 : blockOk 248 = true := by decide +kernel
theorem cB249 : blockOk 249 = true := by decide +kernel

theorem cert9 : ∀ b < 25, blockOk (25 * 9 + b) = true
  | 0, _ => cB225
  | 1, _ => cB226
  | 2, _ => cB227
  | 3, _ => cB228
  | 4, _ => cB229
  | 5, _ => cB230
  | 6, _ => cB231
  | 7, _ => cB232
  | 8, _ => cB233
  | 9, _ => cB234
  | 10, _ => cB235
  | 11, _ => cB236
  | 12, _ => cB237
  | 13, _ => cB238
  | 14, _ => cB239
  | 15, _ => cB240
  | 16, _ => cB241
  | 17, _ => cB242
  | 18, _ => cB243
  | 19, _ => cB244
  | 20, _ => cB245
  | 21, _ => cB246
  | 22, _ => cB247
  | 23, _ => cB248
  | 24, _ => cB249
  | _ + 25, h => absurd h (by omega)

end Four
end IsoStrip
