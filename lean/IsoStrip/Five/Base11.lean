import IsoStrip.Five.BaseDefs

namespace IsoStrip
namespace Five

set_option maxRecDepth 100000

theorem base44 : chunk 706324659511472903633913857 706324659511618181036904579 = true := by decide +kernel
theorem base45 : chunk 706324659511618181036904580 715995913734129136285256704 = true := by decide +kernel
theorem base46 : chunk 715995913734129136285256705 745010285733366263520952320 = true := by decide +kernel
theorem base47 : chunk 745010285733366263520952321 797930038553901815293806656 = true := by decide +kernel

end Five
end IsoStrip
