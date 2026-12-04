import TwinJacobsthal.GUniformCertificate003

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Untrusted factorization proposals; every entry is checked below. -/
def gUniformRows_004 : List (List ℕ) := [
  [5]
]

/-- Factorization, directed sum, and both endpoint inequalities are kernel checked. -/
theorem gUniformBlockCertificate_004 :
    gUniformRows_004.length=1 ∧
    gFactorRowsRun 5 gUniformRows_004 (1000000000000,1000000000005)=some (1666666666666,1666666666672) ∧
    GUniformErrorCell 5 (5+1) 3 3 (1000000000000,1000000000005) (1666666666666,1666666666672) := by
  decide +kernel

/-- The checked block extends coverage of the entire real prefix. -/
theorem gUniformPrefix_6 : GUniformPrefix 6 (1666666666666,1666666666672) := by
  have h := gUniformPrefix_step (n:=5) (k:=1) (a:=3) (b:=3)
    (B:=(1000000000000,1000000000005)) (C:=(1666666666666,1666666666672)) gUniformPrefix_5 gUniformBlockCertificate_004
  exact h

end TwinJacobsthal
