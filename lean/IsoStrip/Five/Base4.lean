import IsoStrip.Five.BaseDefs

namespace IsoStrip
namespace Five

set_option maxRecDepth 100000

theorem base16 : chunk 280782771007559266359329285 280782771007559266359329296 = true := by decide +kernel
theorem base17 : chunk 280782771007559266359329297 280782771016566465614070276 = true := by decide +kernel
theorem base18 : chunk 280782771016566465614070277 280782771016566465614070288 = true := by decide +kernel
theorem base19 : chunk 280782771016566465614070289 280782771304796841765782020 = true := by decide +kernel

end Five
end IsoStrip
