import IsoStrip.Five.BaseDefs

namespace IsoStrip
namespace Five

set_option maxRecDepth 100000

theorem base68 : chunk 1085693381226943465380676641 1085693381226943465380676641 = true := by decide +kernel
theorem base69 : chunk 1085693381226943465380676642 1085693381228069365287519264 = true := by decide +kernel
theorem base70 : chunk 1085693381228069365287519265 1085693381228069365287519265 = true := by decide +kernel
theorem base71 : chunk 1085693381228069365287519266 1085693381228104549659608096 = true := by decide +kernel

end Five
end IsoStrip
