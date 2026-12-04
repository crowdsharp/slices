import TwinJacobsthal.GUniformCertificate001

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Untrusted factorization proposals; every entry is checked below. -/
def gUniformRows_002 : List (List ℕ) := [
  []
]

/-- Factorization, directed sum, and both endpoint inequalities are kernel checked. -/
theorem gUniformBlockCertificate_002 :
    gUniformRows_002.length=1 ∧
    gFactorRowsRun 3 gUniformRows_002 (1000000000000,1000000000003)=some (1000000000000,1000000000004) ∧
    GUniformErrorCell 3 (3+1) 2 2 (1000000000000,1000000000003) (1000000000000,1000000000004) := by
  decide +kernel

/-- The checked block extends coverage of the entire real prefix. -/
theorem gUniformPrefix_4 : GUniformPrefix 4 (1000000000000,1000000000004) := by
  have h := gUniformPrefix_step (n:=3) (k:=1) (a:=2) (b:=2)
    (B:=(1000000000000,1000000000003)) (C:=(1000000000000,1000000000004)) gUniformPrefix_3 gUniformBlockCertificate_002
  exact h

end TwinJacobsthal
