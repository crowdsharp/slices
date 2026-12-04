import TwinJacobsthal.GUniformCertificate037

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Untrusted factorization proposals; every entry is checked below. -/
def gUniformRows_038 : List (List ℕ) := [
  [], [241], [], [], [], [5, 7, 7], [], [13, 19], [], [], [], [251], [], [11, 23], [], []
]

/-- Factorization, directed sum, and both endpoint inequalities are kernel checked. -/
theorem gUniformBlockCertificate_038 :
    gUniformRows_038.length=16 ∧
    gFactorRowsRun 240 gUniformRows_038 (5277017859967,5277017860207)=some (5335972584812,5335972585068) ∧
    GUniformErrorCell 240 (240+16) 8 8 (5277017859967,5277017860207) (5335972584812,5335972585068) := by
  decide +kernel

/-- The checked block extends coverage of the entire real prefix. -/
theorem gUniformPrefix_256 : GUniformPrefix 256 (5335972584812,5335972585068) := by
  have h := gUniformPrefix_step (n:=240) (k:=16) (a:=8) (b:=8)
    (B:=(5277017859967,5277017860207)) (C:=(5335972584812,5335972585068)) gUniformPrefix_240 gUniformBlockCertificate_038
  exact h

end TwinJacobsthal
