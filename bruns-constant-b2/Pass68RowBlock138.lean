import Pass68Check

namespace TwinBrunSieve.Certificate68.RowBlocks
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private theorem row138 : verifiedRow 138 = true := by decide +kernel
private theorem row139 : verifiedRow 139 = true := by decide +kernel
private theorem row140 : verifiedRow 140 = true := by decide +kernel
private theorem row141 : verifiedRow 141 = true := by decide +kernel
private theorem row142 : verifiedRow 142 = true := by decide +kernel
private theorem row143 : verifiedRow 143 = true := by decide +kernel

theorem block138 : checks verifiedRow 138 6 = true := by
  simp only [checks, Nat.reduceAdd, row138, row139, row140, row141, row142, row143, Bool.and_self]

end TwinBrunSieve.Certificate68.RowBlocks
