import Pass68Check

namespace TwinBrunSieve.Certificate68.RowBlocks
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private theorem row108 : verifiedRow 108 = true := by decide +kernel
private theorem row109 : verifiedRow 109 = true := by decide +kernel
private theorem row110 : verifiedRow 110 = true := by decide +kernel
private theorem row111 : verifiedRow 111 = true := by decide +kernel
private theorem row112 : verifiedRow 112 = true := by decide +kernel
private theorem row113 : verifiedRow 113 = true := by decide +kernel

theorem block108 : checks verifiedRow 108 6 = true := by
  simp only [checks, Nat.reduceAdd, row108, row109, row110, row111, row112, row113, Bool.and_self]

end TwinBrunSieve.Certificate68.RowBlocks
