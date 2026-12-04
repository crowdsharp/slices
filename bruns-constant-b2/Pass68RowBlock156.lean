import Pass68Check

namespace TwinBrunSieve.Certificate68.RowBlocks
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private theorem row156 : verifiedRow 156 = true := by decide +kernel
private theorem row157 : verifiedRow 157 = true := by decide +kernel
private theorem row158 : verifiedRow 158 = true := by decide +kernel
private theorem row159 : verifiedRow 159 = true := by decide +kernel
private theorem row160 : verifiedRow 160 = true := by decide +kernel
private theorem row161 : verifiedRow 161 = true := by decide +kernel

theorem block156 : checks verifiedRow 156 6 = true := by
  simp only [checks, Nat.reduceAdd, row156, row157, row158, row159, row160, row161, Bool.and_self]

end TwinBrunSieve.Certificate68.RowBlocks
