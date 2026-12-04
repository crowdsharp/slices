import Pass68Check

namespace TwinBrunSieve.Certificate68.RowBlocks
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private theorem row180 : verifiedRow 180 = true := by decide +kernel
private theorem row181 : verifiedRow 181 = true := by decide +kernel
private theorem row182 : verifiedRow 182 = true := by decide +kernel
private theorem row183 : verifiedRow 183 = true := by decide +kernel
private theorem row184 : verifiedRow 184 = true := by decide +kernel
private theorem row185 : verifiedRow 185 = true := by decide +kernel

theorem block180 : checks verifiedRow 180 6 = true := by
  simp only [checks, Nat.reduceAdd, row180, row181, row182, row183, row184, row185, Bool.and_self]

end TwinBrunSieve.Certificate68.RowBlocks
