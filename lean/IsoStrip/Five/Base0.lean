import IsoStrip.Five.BaseDefs

namespace IsoStrip
namespace Five

set_option maxRecDepth 100000

theorem base0 : chunk 0 116189714281840344528060416 = true := by decide +kernel
theorem base1 : chunk 116189714281840344528060417 121048572389800288977031299 = true := by decide +kernel
theorem base2 : chunk 121048572389800288977031300 121048572389800288977051648 = true := by decide +kernel
theorem base3 : chunk 121048572389800288977051649 121048572389800971763466240 = true := by decide +kernel

end Five
end IsoStrip
