import IsoStrip.Five.BaseDefs

namespace IsoStrip
namespace Five

set_option maxRecDepth 100000

theorem base8 : chunk 199492259030658231195410689 200096721940465545782763776 = true := by decide +kernel
theorem base9 : chunk 200096721940465545782763777 203411518849460574584586768 = true := by decide +kernel
theorem base10 : chunk 203411518849460574584586769 241794908415482772011876352 = true := by decide +kernel
theorem base11 : chunk 241794908415482772011876353 252080532193183274521067523 = true := by decide +kernel

end Five
end IsoStrip
