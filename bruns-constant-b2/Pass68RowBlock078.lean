import Pass68Check

namespace TwinBrunSieve.Certificate68.RowBlocks
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private theorem row78 : verifiedRow 78 = true := by decide +kernel
private theorem row79 : verifiedRow 79 = true := by decide +kernel
private theorem row80 : verifiedRow 80 = true := by decide +kernel
private theorem row81 : verifiedRow 81 = true := by decide +kernel
private theorem row82 : verifiedRow 82 = true := by decide +kernel
private theorem row83 : verifiedRow 83 = true := by decide +kernel

theorem block78 : checks verifiedRow 78 6 = true := by
  simp only [checks, Nat.reduceAdd, row78, row79, row80, row81, row82, row83, Bool.and_self]

end TwinBrunSieve.Certificate68.RowBlocks
