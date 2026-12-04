import Pass68Check

namespace TwinBrunSieve.Certificate68.RowBlocks
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private theorem row150 : verifiedRow 150 = true := by decide +kernel
private theorem row151 : verifiedRow 151 = true := by decide +kernel
private theorem row152 : verifiedRow 152 = true := by decide +kernel
private theorem row153 : verifiedRow 153 = true := by decide +kernel
private theorem row154 : verifiedRow 154 = true := by decide +kernel
private theorem row155 : verifiedRow 155 = true := by decide +kernel

theorem block150 : checks verifiedRow 150 6 = true := by
  simp only [checks, Nat.reduceAdd, row150, row151, row152, row153, row154, row155, Bool.and_self]

end TwinBrunSieve.Certificate68.RowBlocks
