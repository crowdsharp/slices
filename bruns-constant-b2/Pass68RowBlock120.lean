import Pass68Check

namespace TwinBrunSieve.Certificate68.RowBlocks
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private theorem row120 : verifiedRow 120 = true := by decide +kernel
private theorem row121 : verifiedRow 121 = true := by decide +kernel
private theorem row122 : verifiedRow 122 = true := by decide +kernel
private theorem row123 : verifiedRow 123 = true := by decide +kernel
private theorem row124 : verifiedRow 124 = true := by decide +kernel
private theorem row125 : verifiedRow 125 = true := by decide +kernel

theorem block120 : checks verifiedRow 120 6 = true := by
  simp only [checks, Nat.reduceAdd, row120, row121, row122, row123, row124, row125, Bool.and_self]

end TwinBrunSieve.Certificate68.RowBlocks
