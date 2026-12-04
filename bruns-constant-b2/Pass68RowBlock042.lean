import Pass68Check

namespace TwinBrunSieve.Certificate68.RowBlocks
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private theorem row42 : verifiedRow 42 = true := by decide +kernel
private theorem row43 : verifiedRow 43 = true := by decide +kernel
private theorem row44 : verifiedRow 44 = true := by decide +kernel
private theorem row45 : verifiedRow 45 = true := by decide +kernel
private theorem row46 : verifiedRow 46 = true := by decide +kernel
private theorem row47 : verifiedRow 47 = true := by decide +kernel

theorem block42 : checks verifiedRow 42 6 = true := by
  simp only [checks, Nat.reduceAdd, row42, row43, row44, row45, row46, row47, Bool.and_self]

end TwinBrunSieve.Certificate68.RowBlocks
