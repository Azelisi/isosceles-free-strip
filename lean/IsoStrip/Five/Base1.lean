import IsoStrip.Five.BaseDefs

namespace IsoStrip
namespace Five

set_option maxRecDepth 100000

theorem base4 : chunk 121048572389800971763466241 121048586671150530723843074 = true := by decide +kernel
theorem base5 : chunk 121048586671150530723843075 126040266105893917951135874 = true := by decide +kernel
theorem base6 : chunk 126040266105893917951135875 136023653500890199523196928 = true := by decide +kernel
theorem base7 : chunk 136023653500890199523196929 199492259030658231195410688 = true := by decide +kernel

end Five
end IsoStrip
