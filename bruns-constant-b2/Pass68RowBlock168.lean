import Pass68Check

namespace TwinBrunSieve.Certificate68.RowBlocks
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private theorem row168 : verifiedRow 168 = true := by decide +kernel
private theorem row169 : verifiedRow 169 = true := by decide +kernel
private theorem row170 : verifiedRow 170 = true := by decide +kernel
private theorem row171 : verifiedRow 171 = true := by decide +kernel
private theorem row172 : verifiedRow 172 = true := by decide +kernel
private theorem row173 : verifiedRow 173 = true := by decide +kernel

theorem block168 : checks verifiedRow 168 6 = true := by
  simp only [checks, Nat.reduceAdd, row168, row169, row170, row171, row172, row173, Bool.and_self]

end TwinBrunSieve.Certificate68.RowBlocks
