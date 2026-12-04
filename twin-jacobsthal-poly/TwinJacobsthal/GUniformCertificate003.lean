import TwinJacobsthal.GUniformCertificate002

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Untrusted factorization proposals; every entry is checked below. -/
def gUniformRows_003 : List (List ℕ) := [
  []
]

/-- Factorization, directed sum, and both endpoint inequalities are kernel checked. -/
theorem gUniformBlockCertificate_003 :
    gUniformRows_003.length=1 ∧
    gFactorRowsRun 4 gUniformRows_003 (1000000000000,1000000000004)=some (1000000000000,1000000000005) ∧
    GUniformErrorCell 4 (4+1) 2 3 (1000000000000,1000000000004) (1000000000000,1000000000005) := by
  decide +kernel

/-- The checked block extends coverage of the entire real prefix. -/
theorem gUniformPrefix_5 : GUniformPrefix 5 (1000000000000,1000000000005) := by
  have h := gUniformPrefix_step (n:=4) (k:=1) (a:=2) (b:=3)
    (B:=(1000000000000,1000000000004)) (C:=(1000000000000,1000000000005)) gUniformPrefix_4 gUniformBlockCertificate_003
  exact h

end TwinJacobsthal
