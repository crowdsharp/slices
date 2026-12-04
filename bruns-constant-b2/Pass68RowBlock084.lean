import Pass68Check

namespace TwinBrunSieve.Certificate68.RowBlocks
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private theorem row84 : verifiedRow 84 = true := by decide +kernel
private theorem row85 : verifiedRow 85 = true := by decide +kernel
private theorem row86 : verifiedRow 86 = true := by decide +kernel
private theorem row87 : verifiedRow 87 = true := by decide +kernel
private theorem row88 : verifiedRow 88 = true := by decide +kernel
private theorem row89 : verifiedRow 89 = true := by decide +kernel

theorem block84 : checks verifiedRow 84 6 = true := by
  simp only [checks, Nat.reduceAdd, row84, row85, row86, row87, row88, row89, Bool.and_self]

end TwinBrunSieve.Certificate68.RowBlocks
