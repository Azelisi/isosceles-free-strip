import IsoStrip.Five.BaseDefs

namespace IsoStrip
namespace Five

set_option maxRecDepth 100000

theorem base48 : chunk 797930038553901815293806657 797930038553901817441355840 = true := by decide +kernel
theorem base49 : chunk 797930038553901817441355841 851197151887888478781867040 = true := by decide +kernel
theorem base50 : chunk 851197151887888478781867041 929702952890770568534556684 = true := by decide +kernel
theorem base51 : chunk 929702952890770568534556685 930950875127332688552263680 = true := by decide +kernel

end Five
end IsoStrip
