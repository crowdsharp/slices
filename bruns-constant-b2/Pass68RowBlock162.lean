import Pass68Check

namespace TwinBrunSieve.Certificate68.RowBlocks
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private theorem row162 : verifiedRow 162 = true := by decide +kernel
private theorem row163 : verifiedRow 163 = true := by decide +kernel
private theorem row164 : verifiedRow 164 = true := by decide +kernel
private theorem row165 : verifiedRow 165 = true := by decide +kernel
private theorem row166 : verifiedRow 166 = true := by decide +kernel
private theorem row167 : verifiedRow 167 = true := by decide +kernel

theorem block162 : checks verifiedRow 162 6 = true := by
  simp only [checks, Nat.reduceAdd, row162, row163, row164, row165, row166, row167, Bool.and_self]

end TwinBrunSieve.Certificate68.RowBlocks
