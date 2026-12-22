import IsoStrip.Five.BaseDefs

namespace IsoStrip
namespace Five

set_option maxRecDepth 100000

theorem base24 : chunk 290766158123332357734015237 290766158123332357734015240 = true := by decide +kernel
theorem base25 : chunk 290766158123332357734015241 290766158411562733885726980 = true := by decide +kernel
theorem base26 : chunk 290766158411562733885726981 290766158411562733885726984 = true := by decide +kernel
theorem base27 : chunk 290766158411562733885726985 350666482902411146351882240 = true := by decide +kernel

end Five
end IsoStrip
