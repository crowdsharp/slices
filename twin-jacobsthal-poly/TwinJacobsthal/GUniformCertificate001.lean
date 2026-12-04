import TwinJacobsthal.GUniformCertificate000

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Untrusted factorization proposals; every entry is checked below. -/
def gUniformRows_001 : List (List ℕ) := [
  []
]

/-- Factorization, directed sum, and both endpoint inequalities are kernel checked. -/
theorem gUniformBlockCertificate_001 :
    gUniformRows_001.length=1 ∧
    gFactorRowsRun 2 gUniformRows_001 (1000000000000,1000000000002)=some (1000000000000,1000000000003) ∧
    GUniformErrorCell 2 (2+1) 1 2 (1000000000000,1000000000002) (1000000000000,1000000000003) := by
  decide +kernel

/-- The checked block extends coverage of the entire real prefix. -/
theorem gUniformPrefix_3 : GUniformPrefix 3 (1000000000000,1000000000003) := by
  have h := gUniformPrefix_step (n:=2) (k:=1) (a:=1) (b:=2)
    (B:=(1000000000000,1000000000002)) (C:=(1000000000000,1000000000003)) gUniformPrefix_2 gUniformBlockCertificate_001
  exact h

end TwinJacobsthal
