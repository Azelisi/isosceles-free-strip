import IsoStrip.Four.Defs

namespace IsoStrip
namespace Four

theorem cB275 : blockOk 275 = true := by decide +kernel
theorem cB276 : blockOk 276 = true := by decide +kernel
theorem cB277 : blockOk 277 = true := by decide +kernel
theorem cB278 : blockOk 278 = true := by decide +kernel
theorem cB279 : blockOk 279 = true := by decide +kernel
theorem cB280 : blockOk 280 = true := by decide +kernel
theorem cB281 : blockOk 281 = true := by decide +kernel
theorem cB282 : blockOk 282 = true := by decide +kernel
theorem cB283 : blockOk 283 = true := by decide +kernel
theorem cB284 : blockOk 284 = true := by decide +kernel
theorem cB285 : blockOk 285 = true := by decide +kernel
theorem cB286 : blockOk 286 = true := by decide +kernel
theorem cB287 : blockOk 287 = true := by decide +kernel
theorem cB288 : blockOk 288 = true := by decide +kernel
theorem cB289 : blockOk 289 = true := by decide +kernel
theorem cB290 : blockOk 290 = true := by decide +kernel
theorem cB291 : blockOk 291 = true := by decide +kernel
theorem cB292 : blockOk 292 = true := by decide +kernel
theorem cB293 : blockOk 293 = true := by decide +kernel
theorem cB294 : blockOk 294 = true := by decide +kernel
theorem cB295 : blockOk 295 = true := by decide +kernel
theorem cB296 : blockOk 296 = true := by decide +kernel
theorem cB297 : blockOk 297 = true := by decide +kernel
theorem cB298 : blockOk 298 = true := by decide +kernel
theorem cB299 : blockOk 299 = true := by decide +kernel

theorem cert11 : ∀ b < 25, blockOk (25 * 11 + b) = true
  | 0, _ => cB275
  | 1, _ => cB276
  | 2, _ => cB277
  | 3, _ => cB278
  | 4, _ => cB279
  | 5, _ => cB280
  | 6, _ => cB281
  | 7, _ => cB282
  | 8, _ => cB283
  | 9, _ => cB284
  | 10, _ => cB285
  | 11, _ => cB286
  | 12, _ => cB287
  | 13, _ => cB288
  | 14, _ => cB289
  | 15, _ => cB290
  | 16, _ => cB291
  | 17, _ => cB292
  | 18, _ => cB293
  | 19, _ => cB294
  | 20, _ => cB295
  | 21, _ => cB296
  | 22, _ => cB297
  | 23, _ => cB298
  | 24, _ => cB299
  | _ + 25, h => absurd h (by omega)

end Four
end IsoStrip
