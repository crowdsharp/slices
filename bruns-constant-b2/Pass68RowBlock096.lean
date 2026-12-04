import Pass68Check

namespace TwinBrunSieve.Certificate68.RowBlocks
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private theorem row96 : verifiedRow 96 = true := by decide +kernel
private theorem row97 : verifiedRow 97 = true := by decide +kernel
private theorem row98 : verifiedRow 98 = true := by decide +kernel
private theorem row99 : verifiedRow 99 = true := by decide +kernel
private theorem row100 : verifiedRow 100 = true := by decide +kernel
private theorem row101 : verifiedRow 101 = true := by decide +kernel

theorem block96 : checks verifiedRow 96 6 = true := by
  simp only [checks, Nat.reduceAdd, row96, row97, row98, row99, row100, row101, Bool.and_self]

end TwinBrunSieve.Certificate68.RowBlocks
