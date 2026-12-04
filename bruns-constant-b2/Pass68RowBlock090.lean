import Pass68Check

namespace TwinBrunSieve.Certificate68.RowBlocks
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private theorem row90 : verifiedRow 90 = true := by decide +kernel
private theorem row91 : verifiedRow 91 = true := by decide +kernel
private theorem row92 : verifiedRow 92 = true := by decide +kernel
private theorem row93 : verifiedRow 93 = true := by decide +kernel
private theorem row94 : verifiedRow 94 = true := by decide +kernel
private theorem row95 : verifiedRow 95 = true := by decide +kernel

theorem block90 : checks verifiedRow 90 6 = true := by
  simp only [checks, Nat.reduceAdd, row90, row91, row92, row93, row94, row95, Bool.and_self]

end TwinBrunSieve.Certificate68.RowBlocks
