import Pass68Check

namespace TwinBrunSieve.Certificate68.RowBlocks
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private theorem row114 : verifiedRow 114 = true := by decide +kernel
private theorem row115 : verifiedRow 115 = true := by decide +kernel
private theorem row116 : verifiedRow 116 = true := by decide +kernel
private theorem row117 : verifiedRow 117 = true := by decide +kernel
private theorem row118 : verifiedRow 118 = true := by decide +kernel
private theorem row119 : verifiedRow 119 = true := by decide +kernel

theorem block114 : checks verifiedRow 114 6 = true := by
  simp only [checks, Nat.reduceAdd, row114, row115, row116, row117, row118, row119, Bool.and_self]

end TwinBrunSieve.Certificate68.RowBlocks
