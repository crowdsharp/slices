import Pass68Check

namespace TwinBrunSieve.Certificate68.RowBlocks
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private theorem row60 : verifiedRow 60 = true := by decide +kernel
private theorem row61 : verifiedRow 61 = true := by decide +kernel
private theorem row62 : verifiedRow 62 = true := by decide +kernel
private theorem row63 : verifiedRow 63 = true := by decide +kernel
private theorem row64 : verifiedRow 64 = true := by decide +kernel
private theorem row65 : verifiedRow 65 = true := by decide +kernel

theorem block60 : checks verifiedRow 60 6 = true := by
  simp only [checks, Nat.reduceAdd, row60, row61, row62, row63, row64, row65, Bool.and_self]

end TwinBrunSieve.Certificate68.RowBlocks
