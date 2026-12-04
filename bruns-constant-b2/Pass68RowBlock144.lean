import Pass68Check

namespace TwinBrunSieve.Certificate68.RowBlocks
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private theorem row144 : verifiedRow 144 = true := by decide +kernel
private theorem row145 : verifiedRow 145 = true := by decide +kernel
private theorem row146 : verifiedRow 146 = true := by decide +kernel
private theorem row147 : verifiedRow 147 = true := by decide +kernel
private theorem row148 : verifiedRow 148 = true := by decide +kernel
private theorem row149 : verifiedRow 149 = true := by decide +kernel

theorem block144 : checks verifiedRow 144 6 = true := by
  simp only [checks, Nat.reduceAdd, row144, row145, row146, row147, row148, row149, Bool.and_self]

end TwinBrunSieve.Certificate68.RowBlocks
