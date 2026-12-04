import Pass68Check

namespace TwinBrunSieve.Certificate68.RowBlocks
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private theorem row30 : verifiedRow 30 = true := by decide +kernel
private theorem row31 : verifiedRow 31 = true := by decide +kernel
private theorem row32 : verifiedRow 32 = true := by decide +kernel
private theorem row33 : verifiedRow 33 = true := by decide +kernel
private theorem row34 : verifiedRow 34 = true := by decide +kernel
private theorem row35 : verifiedRow 35 = true := by decide +kernel

theorem block30 : checks verifiedRow 30 6 = true := by
  simp only [checks, Nat.reduceAdd, row30, row31, row32, row33, row34, row35, Bool.and_self]

end TwinBrunSieve.Certificate68.RowBlocks
