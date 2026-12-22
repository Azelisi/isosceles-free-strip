import IsoStrip.Five.BaseDefs

namespace IsoStrip
namespace Five

set_option maxRecDepth 100000

theorem base36 : chunk 484194289545144431768764417 522879897336166544956194816 = true := by decide +kernel
theorem base37 : chunk 522879897336166544956194817 599646686299605107195510784 = true := by decide +kernel
theorem base38 : chunk 599646686299605107195510785 643186318425610191925936128 = true := by decide +kernel
theorem base39 : chunk 643186318425610191925936129 697589195528212034478932226 = true := by decide +kernel

end Five
end IsoStrip
