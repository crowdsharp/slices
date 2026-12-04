import TwinJacobsthal.GUniformCertificate004

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Untrusted factorization proposals; every entry is checked below. -/
def gUniformRows_005 : List (List ℕ) := [
  []
]

/-- Factorization, directed sum, and both endpoint inequalities are kernel checked. -/
theorem gUniformBlockCertificate_005 :
    gUniformRows_005.length=1 ∧
    gFactorRowsRun 6 gUniformRows_005 (1666666666666,1666666666672)=some (1666666666666,1666666666673) ∧
    GUniformErrorCell 6 (6+1) 3 3 (1666666666666,1666666666672) (1666666666666,1666666666673) := by
  decide +kernel

/-- The checked block extends coverage of the entire real prefix. -/
theorem gUniformPrefix_7 : GUniformPrefix 7 (1666666666666,1666666666673) := by
  have h := gUniformPrefix_step (n:=6) (k:=1) (a:=3) (b:=3)
    (B:=(1666666666666,1666666666672)) (C:=(1666666666666,1666666666673)) gUniformPrefix_6 gUniformBlockCertificate_005
  exact h

end TwinJacobsthal
