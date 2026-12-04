import Pass68Check

namespace TwinBrunSieve.Certificate68.RowBlocks
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private theorem row174 : verifiedRow 174 = true := by decide +kernel
private theorem row175 : verifiedRow 175 = true := by decide +kernel
private theorem row176 : verifiedRow 176 = true := by decide +kernel
private theorem row177 : verifiedRow 177 = true := by decide +kernel
private theorem row178 : verifiedRow 178 = true := by decide +kernel
private theorem row179 : verifiedRow 179 = true := by decide +kernel

theorem block174 : checks verifiedRow 174 6 = true := by
  simp only [checks, Nat.reduceAdd, row174, row175, row176, row177, row178, row179, Bool.and_self]

end TwinBrunSieve.Certificate68.RowBlocks
