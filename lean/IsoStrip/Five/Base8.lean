import IsoStrip.Five.BaseDefs

namespace IsoStrip
namespace Five

set_option maxRecDepth 100000

theorem base32 : chunk 353162329755809090382069761 353162329755809111874224131 = true := by decide +kernel
theorem base33 : chunk 353162329755809111874224132 368137410871116585798602883 = true := by decide +kernel
theorem base34 : chunk 368137410871116585798602884 465475438159878809914458124 = true := by decide +kernel
theorem base35 : chunk 465475438159878809914458125 484194289545144431768764416 = true := by decide +kernel

end Five
end IsoStrip
