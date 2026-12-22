import IsoStrip.Five.BaseDefs

namespace IsoStrip
namespace Five

set_option maxRecDepth 100000

theorem base60 : chunk 1084445457802568931846719553 1084445457802568931846719554 = true := by decide +kernel
theorem base61 : chunk 1084445457802568931846719555 1084445457838597728865683520 = true := by decide +kernel
theorem base62 : chunk 1084445457838597728865683521 1084445457838597728865683522 = true := by decide +kernel
theorem base63 : chunk 1084445457838597728865683523 1085693380037993163754865696 = true := by decide +kernel

end Five
end IsoStrip
