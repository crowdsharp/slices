import Pass68Check

namespace TwinBrunSieve.Certificate68.RowBlocks
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private theorem row54 : verifiedRow 54 = true := by decide +kernel
private theorem row55 : verifiedRow 55 = true := by decide +kernel
private theorem row56 : verifiedRow 56 = true := by decide +kernel
private theorem row57 : verifiedRow 57 = true := by decide +kernel
private theorem row58 : verifiedRow 58 = true := by decide +kernel
private theorem row59 : verifiedRow 59 = true := by decide +kernel

theorem block54 : checks verifiedRow 54 6 = true := by
  simp only [checks, Nat.reduceAdd, row54, row55, row56, row57, row58, row59, Bool.and_self]

end TwinBrunSieve.Certificate68.RowBlocks
