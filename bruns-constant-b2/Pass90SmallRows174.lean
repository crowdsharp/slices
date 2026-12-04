import Pass90SmallPacked

namespace TwinBrunSieve.Certificate90SmallPure
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
private theorem row174 : strongRow 174=true := by decide +kernel
private theorem row175 : strongRow 175=true := by decide +kernel
private theorem row176 : strongRow 176=true := by decide +kernel
private theorem row177 : strongRow 177=true := by decide +kernel
private theorem row178 : strongRow 178=true := by decide +kernel
private theorem row179 : strongRow 179=true := by decide +kernel
theorem packedRows174 : rows 174 6=true := by
  change ((((((true && strongRow 174) && strongRow 175) && strongRow 176) && strongRow 177) && strongRow 178) && strongRow 179) = true
  simp only [row174,row175,row176,row177,row178,row179,Bool.and_self]
end TwinBrunSieve.Certificate90SmallPure
