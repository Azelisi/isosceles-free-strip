import IsoStrip.Five.BaseDefs

namespace IsoStrip
namespace Five

set_option maxRecDepth 100000

theorem base28 : chunk 350666482902411146351882241 350666482902411148634755201 = true := by decide +kernel
theorem base29 : chunk 350666482902411148634755202 350666482902483785142501889 = true := by decide +kernel
theorem base30 : chunk 350666482902483785142501890 350666485282636188207809033 = true := by decide +kernel
theorem base31 : chunk 350666485282636188207809034 353162329755809090382069760 = true := by decide +kernel

end Five
end IsoStrip
