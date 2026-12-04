import Pass68Check

namespace TwinBrunSieve.Certificate68.RowBlocks
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private theorem row6 : verifiedRow 6 = true := by decide +kernel
private theorem row7 : verifiedRow 7 = true := by decide +kernel
private theorem row8 : verifiedRow 8 = true := by decide +kernel
private theorem row9 : verifiedRow 9 = true := by decide +kernel
private theorem row10 : verifiedRow 10 = true := by decide +kernel
private theorem row11 : verifiedRow 11 = true := by decide +kernel

theorem block6 : checks verifiedRow 6 6 = true := by
  simp only [checks, Nat.reduceAdd, row6, row7, row8, row9, row10, row11, Bool.and_self]

end TwinBrunSieve.Certificate68.RowBlocks
