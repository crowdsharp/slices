import Pass68Check

namespace TwinBrunSieve.Certificate68.RowBlocks
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private theorem row132 : verifiedRow 132 = true := by decide +kernel
private theorem row133 : verifiedRow 133 = true := by decide +kernel
private theorem row134 : verifiedRow 134 = true := by decide +kernel
private theorem row135 : verifiedRow 135 = true := by decide +kernel
private theorem row136 : verifiedRow 136 = true := by decide +kernel
private theorem row137 : verifiedRow 137 = true := by decide +kernel

theorem block132 : checks verifiedRow 132 6 = true := by
  simp only [checks, Nat.reduceAdd, row132, row133, row134, row135, row136, row137, Bool.and_self]

end TwinBrunSieve.Certificate68.RowBlocks
