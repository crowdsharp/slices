import Pass68Check

namespace TwinBrunSieve.Certificate68.RowBlocks
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private theorem row18 : verifiedRow 18 = true := by decide +kernel
private theorem row19 : verifiedRow 19 = true := by decide +kernel
private theorem row20 : verifiedRow 20 = true := by decide +kernel
private theorem row21 : verifiedRow 21 = true := by decide +kernel
private theorem row22 : verifiedRow 22 = true := by decide +kernel
private theorem row23 : verifiedRow 23 = true := by decide +kernel

theorem block18 : checks verifiedRow 18 6 = true := by
  simp only [checks, Nat.reduceAdd, row18, row19, row20, row21, row22, row23, Bool.and_self]

end TwinBrunSieve.Certificate68.RowBlocks
