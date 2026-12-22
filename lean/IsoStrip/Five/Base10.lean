import IsoStrip.Five.BaseDefs

namespace IsoStrip
namespace Five

set_option maxRecDepth 100000

theorem base40 : chunk 697589195528212034478932227 701332965804822292835995778 = true := by decide +kernel
theorem base41 : chunk 701332965804822292835995779 701332965820439649592573952 = true := by decide +kernel
theorem base42 : chunk 701332965820439649592573953 706324654751168112430681106 = true := by decide +kernel
theorem base43 : chunk 706324654751168112430681107 706324659511472903633913856 = true := by decide +kernel

end Five
end IsoStrip
