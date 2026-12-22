import IsoStrip.Five.BaseDefs

namespace IsoStrip
namespace Five

set_option maxRecDepth 100000

theorem base56 : chunk 933446723170831094379581572 933446723170852942774305824 = true := by decide +kernel
theorem base57 : chunk 933446723170852942774305825 969636502545099084844304448 = true := by decide +kernel
theorem base58 : chunk 969636502545099084844304449 1084445457765348199729463296 = true := by decide +kernel
theorem base59 : chunk 1084445457765348199729463297 1084445457802568931846719552 = true := by decide +kernel

end Five
end IsoStrip
