import Pass68Check

namespace TwinBrunSieve.Certificate68.RowBlocks
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private theorem row126 : verifiedRow 126 = true := by decide +kernel
private theorem row127 : verifiedRow 127 = true := by decide +kernel
private theorem row128 : verifiedRow 128 = true := by decide +kernel
private theorem row129 : verifiedRow 129 = true := by decide +kernel
private theorem row130 : verifiedRow 130 = true := by decide +kernel
private theorem row131 : verifiedRow 131 = true := by decide +kernel

theorem block126 : checks verifiedRow 126 6 = true := by
  simp only [checks, Nat.reduceAdd, row126, row127, row128, row129, row130, row131, Bool.and_self]

end TwinBrunSieve.Certificate68.RowBlocks
