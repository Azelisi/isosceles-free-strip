import IsoStrip.Five.BaseDefs

namespace IsoStrip
namespace Five

set_option maxRecDepth 100000

theorem base64 : chunk 1085693380037993163754865697 1085693380037993163754865697 = true := by decide +kernel
theorem base65 : chunk 1085693380037993163754865698 1085693381190914668361712672 = true := by decide +kernel
theorem base66 : chunk 1085693381190914668361712673 1085693381190914668361712673 = true := by decide +kernel
theorem base67 : chunk 1085693381190914668361712674 1085693381226943465380676640 = true := by decide +kernel

end Five
end IsoStrip
