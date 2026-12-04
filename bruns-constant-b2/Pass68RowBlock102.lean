import Pass68Check

namespace TwinBrunSieve.Certificate68.RowBlocks
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private theorem row102 : verifiedRow 102 = true := by decide +kernel
private theorem row103 : verifiedRow 103 = true := by decide +kernel
private theorem row104 : verifiedRow 104 = true := by decide +kernel
private theorem row105 : verifiedRow 105 = true := by decide +kernel
private theorem row106 : verifiedRow 106 = true := by decide +kernel
private theorem row107 : verifiedRow 107 = true := by decide +kernel

theorem block102 : checks verifiedRow 102 6 = true := by
  simp only [checks, Nat.reduceAdd, row102, row103, row104, row105, row106, row107, Bool.and_self]

end TwinBrunSieve.Certificate68.RowBlocks
