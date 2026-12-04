import Pass68Check

namespace TwinBrunSieve.Certificate68.RowBlocks
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private theorem row24 : verifiedRow 24 = true := by decide +kernel
private theorem row25 : verifiedRow 25 = true := by decide +kernel
private theorem row26 : verifiedRow 26 = true := by decide +kernel
private theorem row27 : verifiedRow 27 = true := by decide +kernel
private theorem row28 : verifiedRow 28 = true := by decide +kernel
private theorem row29 : verifiedRow 29 = true := by decide +kernel

theorem block24 : checks verifiedRow 24 6 = true := by
  simp only [checks, Nat.reduceAdd, row24, row25, row26, row27, row28, row29, Bool.and_self]

end TwinBrunSieve.Certificate68.RowBlocks
