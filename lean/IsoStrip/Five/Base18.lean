import IsoStrip.Five.BaseDefs

namespace IsoStrip
namespace Five

set_option maxRecDepth 100000

theorem base72 : chunk 1085693381228104549659608097 1085693381228104549659608097 = true := by decide +kernel
theorem base73 : chunk 1085693381228104549659608098 1237940039285380274899124223 = true := by decide +kernel

end Five
end IsoStrip
