import Goldbach.V61MidpointTier6Slice0000
import Goldbach.V61MidpointTier6Slice0001
import Goldbach.V61MidpointTier6Slice0002
import Goldbach.V61MidpointTier6Slice0003
import Goldbach.V61MidpointTier6Slice0004
import Goldbach.V61MidpointTier6Slice0005
import Goldbach.V61MidpointTier6Slice0006
import Goldbach.V61MidpointTier6Slice0007
import Goldbach.V61MidpointTier6Slice0008
import Goldbach.V61MidpointTier6Slice0009
import Goldbach.V61MidpointTier6Slice0010
import Goldbach.V61MidpointTier6Slice0011
import Goldbach.V61MidpointTier6Slice0012

namespace Goldbach.MidpointPacked

theorem tier6 : Covered 40729680599249024150621323470 372 39753 206766 :=
  (((tier6Slice0000.append (tier6Slice0001.append tier6Slice0002)).append (tier6Slice0003.append (tier6Slice0004.append tier6Slice0005))).append ((tier6Slice0006.append (tier6Slice0007.append tier6Slice0008)).append ((tier6Slice0009.append tier6Slice0010).append (tier6Slice0011.append tier6Slice0012))))

end Goldbach.MidpointPacked
