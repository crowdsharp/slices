import Pass68Check

namespace TwinBrunSieve.Certificate68.RowBlocks
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private theorem row48 : verifiedRow 48 = true := by decide +kernel
private theorem row49 : verifiedRow 49 = true := by decide +kernel
private theorem row50 : verifiedRow 50 = true := by decide +kernel
private theorem row51 : verifiedRow 51 = true := by decide +kernel
private theorem row52 : verifiedRow 52 = true := by decide +kernel
private theorem row53 : verifiedRow 53 = true := by decide +kernel

theorem block48 : checks verifiedRow 48 6 = true := by
  simp only [checks, Nat.reduceAdd, row48, row49, row50, row51, row52, row53, Bool.and_self]

end TwinBrunSieve.Certificate68.RowBlocks
