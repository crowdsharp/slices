import Pass90SmallPacked

namespace TwinBrunSieve.Certificate90SmallPure
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
private theorem row180 : strongRow 180=true := by decide +kernel
private theorem row181 : strongRow 181=true := by decide +kernel
private theorem row182 : strongRow 182=true := by decide +kernel
private theorem row183 : strongRow 183=true := by decide +kernel
private theorem row184 : strongRow 184=true := by decide +kernel
private theorem row185 : strongRow 185=true := by decide +kernel
theorem packedRows180 : rows 180 6=true := by
  change ((((((true && strongRow 180) && strongRow 181) && strongRow 182) && strongRow 183) && strongRow 184) && strongRow 185) = true
  simp only [row180,row181,row182,row183,row184,row185,Bool.and_self]
end TwinBrunSieve.Certificate90SmallPure
