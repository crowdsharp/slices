import Pass68Check

namespace TwinBrunSieve.Certificate68.RowBlocks
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private theorem row12 : verifiedRow 12 = true := by decide +kernel
private theorem row13 : verifiedRow 13 = true := by decide +kernel
private theorem row14 : verifiedRow 14 = true := by decide +kernel
private theorem row15 : verifiedRow 15 = true := by decide +kernel
private theorem row16 : verifiedRow 16 = true := by decide +kernel
private theorem row17 : verifiedRow 17 = true := by decide +kernel

theorem block12 : checks verifiedRow 12 6 = true := by
  simp only [checks, Nat.reduceAdd, row12, row13, row14, row15, row16, row17, Bool.and_self]

end TwinBrunSieve.Certificate68.RowBlocks
