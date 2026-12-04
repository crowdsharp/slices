import Pass68Check

namespace TwinBrunSieve.Certificate68.RowBlocks
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private theorem row0 : verifiedRow 0 = true := by decide +kernel
private theorem row1 : verifiedRow 1 = true := by decide +kernel
private theorem row2 : verifiedRow 2 = true := by decide +kernel
private theorem row3 : verifiedRow 3 = true := by decide +kernel
private theorem row4 : verifiedRow 4 = true := by decide +kernel
private theorem row5 : verifiedRow 5 = true := by decide +kernel

theorem block0 : checks verifiedRow 0 6 = true := by
  simp only [checks, Nat.reduceAdd, row0, row1, row2, row3, row4, row5, Bool.and_self]

end TwinBrunSieve.Certificate68.RowBlocks
