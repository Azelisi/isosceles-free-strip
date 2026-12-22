import IsoStrip.Five.FarDefs

namespace IsoStrip
namespace Five

set_option maxRecDepth 100000

theorem first4 : chunkF 706324659511618181041098883 933446721870307743920849952 = true := by decide +kernel
theorem first5 : chunkF 933446721870307743920849953 1085693381189788768458129408 = true := by decide +kernel
theorem first6 : chunkF 1085693381189788768458129409 1237940039285380274899124223 = true := by decide +kernel

end Five
end IsoStrip
