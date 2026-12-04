import Pass68Check

namespace TwinBrunSieve.Certificate68.RowBlocks
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private theorem row72 : verifiedRow 72 = true := by decide +kernel
private theorem row73 : verifiedRow 73 = true := by decide +kernel
private theorem row74 : verifiedRow 74 = true := by decide +kernel
private theorem row75 : verifiedRow 75 = true := by decide +kernel
private theorem row76 : verifiedRow 76 = true := by decide +kernel
private theorem row77 : verifiedRow 77 = true := by decide +kernel

theorem block72 : checks verifiedRow 72 6 = true := by
  simp only [checks, Nat.reduceAdd, row72, row73, row74, row75, row76, row77, Bool.and_self]

end TwinBrunSieve.Certificate68.RowBlocks
