import IsoStrip.Five.BaseDefs

namespace IsoStrip
namespace Five

set_option maxRecDepth 100000

theorem base12 : chunk 252080532193183274521067524 280782771007260182016688128 = true := by decide +kernel
theorem base13 : chunk 280782771007260182016688129 280782771007277791382618628 = true := by decide +kernel
theorem base14 : chunk 280782771007277791382618629 280782771007277791382618640 = true := by decide +kernel
theorem base15 : chunk 280782771007277791382618641 280782771007559266359329284 = true := by decide +kernel

end Five
end IsoStrip
