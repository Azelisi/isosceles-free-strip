import IsoStrip.Four.Defs

namespace IsoStrip
namespace Four

theorem cB250 : blockOk 250 = true := by decide +kernel
theorem cB251 : blockOk 251 = true := by decide +kernel
theorem cB252 : blockOk 252 = true := by decide +kernel
theorem cB253 : blockOk 253 = true := by decide +kernel
theorem cB254 : blockOk 254 = true := by decide +kernel
theorem cB255 : blockOk 255 = true := by decide +kernel
theorem cB256 : blockOk 256 = true := by decide +kernel
theorem cB257 : blockOk 257 = true := by decide +kernel
theorem cB258 : blockOk 258 = true := by decide +kernel
theorem cB259 : blockOk 259 = true := by decide +kernel
theorem cB260 : blockOk 260 = true := by decide +kernel
theorem cB261 : blockOk 261 = true := by decide +kernel
theorem cB262 : blockOk 262 = true := by decide +kernel
theorem cB263 : blockOk 263 = true := by decide +kernel
theorem cB264 : blockOk 264 = true := by decide +kernel
theorem cB265 : blockOk 265 = true := by decide +kernel
theorem cB266 : blockOk 266 = true := by decide +kernel
theorem cB267 : blockOk 267 = true := by decide +kernel
theorem cB268 : blockOk 268 = true := by decide +kernel
theorem cB269 : blockOk 269 = true := by decide +kernel
theorem cB270 : blockOk 270 = true := by decide +kernel
theorem cB271 : blockOk 271 = true := by decide +kernel
theorem cB272 : blockOk 272 = true := by decide +kernel
theorem cB273 : blockOk 273 = true := by decide +kernel
theorem cB274 : blockOk 274 = true := by decide +kernel

theorem cert10 : ∀ b < 25, blockOk (25 * 10 + b) = true
  | 0, _ => cB250
  | 1, _ => cB251
  | 2, _ => cB252
  | 3, _ => cB253
  | 4, _ => cB254
  | 5, _ => cB255
  | 6, _ => cB256
  | 7, _ => cB257
  | 8, _ => cB258
  | 9, _ => cB259
  | 10, _ => cB260
  | 11, _ => cB261
  | 12, _ => cB262
  | 13, _ => cB263
  | 14, _ => cB264
  | 15, _ => cB265
  | 16, _ => cB266
  | 17, _ => cB267
  | 18, _ => cB268
  | 19, _ => cB269
  | 20, _ => cB270
  | 21, _ => cB271
  | 22, _ => cB272
  | 23, _ => cB273
  | 24, _ => cB274
  | _ + 25, h => absurd h (by omega)

end Four
end IsoStrip
