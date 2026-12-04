import Goldbach.V61MidpointTier5Slice0000
import Goldbach.V61MidpointTier5Slice0001
import Goldbach.V61MidpointTier5Slice0002
import Goldbach.V61MidpointTier5Slice0003
import Goldbach.V61MidpointTier5Slice0004
import Goldbach.V61MidpointTier5Slice0005
import Goldbach.V61MidpointTier5Slice0006
import Goldbach.V61MidpointTier5Slice0007
import Goldbach.V61MidpointTier5Slice0008

namespace Goldbach.MidpointPacked

theorem tier5 : Covered 304250263527210 210 6083 33670 :=
  (((tier5Slice0000.append tier5Slice0001).append (tier5Slice0002.append tier5Slice0003)).append ((tier5Slice0004.append tier5Slice0005).append (tier5Slice0006.append (tier5Slice0007.append tier5Slice0008))))

end Goldbach.MidpointPacked
