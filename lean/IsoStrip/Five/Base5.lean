import IsoStrip.Five.BaseDefs

namespace IsoStrip
namespace Five

set_option maxRecDepth 100000

theorem base20 : chunk 280782771304796841765782021 280782771304796841765782032 = true := by decide +kernel
theorem base21 : chunk 280782771304796841765782033 280782780528168878620557828 = true := by decide +kernel
theorem base22 : chunk 280782780528168878620557829 280782780528168878620557840 = true := by decide +kernel
theorem base23 : chunk 280782780528168878620557841 290766158123332357734015236 = true := by decide +kernel

end Five
end IsoStrip
