import IsoStrip.Five.BaseDefs

namespace IsoStrip
namespace Five

set_option maxRecDepth 100000

theorem base52 : chunk 930950875127332688552263681 933404073003628895898959872 = true := by decide +kernel
theorem base53 : chunk 933404073003628895898959873 933446723170827689440347168 = true := by decide +kernel
theorem base54 : chunk 933446723170827689440347169 933446723170831094379544608 = true := by decide +kernel
theorem base55 : chunk 933446723170831094379544609 933446723170831094379581571 = true := by decide +kernel

end Five
end IsoStrip
