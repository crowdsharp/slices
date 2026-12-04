import Pass68Check

namespace TwinBrunSieve.Certificate68.RowBlocks
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private theorem row36 : verifiedRow 36 = true := by decide +kernel
private theorem row37 : verifiedRow 37 = true := by decide +kernel
private theorem row38 : verifiedRow 38 = true := by decide +kernel
private theorem row39 : verifiedRow 39 = true := by decide +kernel
private theorem row40 : verifiedRow 40 = true := by decide +kernel
private theorem row41 : verifiedRow 41 = true := by decide +kernel

theorem block36 : checks verifiedRow 36 6 = true := by
  simp only [checks, Nat.reduceAdd, row36, row37, row38, row39, row40, row41, Bool.and_self]

end TwinBrunSieve.Certificate68.RowBlocks
