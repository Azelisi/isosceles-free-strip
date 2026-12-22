import IsoStrip.Five.FarDefs

namespace IsoStrip
namespace Five

set_option maxRecDepth 100000

theorem first0 : chunkF 0 136023653509897398775709696 = true := by decide +kernel
theorem first1 : chunkF 136023653509897398775709697 350666482902411146418000000 = true := by decide +kernel
theorem first2 : chunkF 350666482902411146418000001 522879325477002206653710336 = true := by decide +kernel
theorem first3 : chunkF 522879325477002206653710337 706324659511618181041098882 = true := by decide +kernel

end Five
end IsoStrip
