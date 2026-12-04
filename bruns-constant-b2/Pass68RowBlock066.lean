import Pass68Check

namespace TwinBrunSieve.Certificate68.RowBlocks
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private theorem row66 : verifiedRow 66 = true := by decide +kernel
private theorem row67 : verifiedRow 67 = true := by decide +kernel
private theorem row68 : verifiedRow 68 = true := by decide +kernel
private theorem row69 : verifiedRow 69 = true := by decide +kernel
private theorem row70 : verifiedRow 70 = true := by decide +kernel
private theorem row71 : verifiedRow 71 = true := by decide +kernel

theorem block66 : checks verifiedRow 66 6 = true := by
  simp only [checks, Nat.reduceAdd, row66, row67, row68, row69, row70, row71, Bool.and_self]

end TwinBrunSieve.Certificate68.RowBlocks
