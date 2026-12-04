import TwinJacobsthal.GUniformCertificate005

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Untrusted factorization proposals; every entry is checked below. -/
def gUniformRows_006 : List (List ℕ) := [
  [7]
]

/-- Factorization, directed sum, and both endpoint inequalities are kernel checked. -/
theorem gUniformBlockCertificate_006 :
    gUniformRows_006.length=1 ∧
    gFactorRowsRun 7 gUniformRows_006 (1666666666666,1666666666673)=some (2066666666666,2066666666674) ∧
    GUniformErrorCell 7 (7+1) 3 3 (1666666666666,1666666666673) (2066666666666,2066666666674) := by
  decide +kernel

/-- The checked block extends coverage of the entire real prefix. -/
theorem gUniformPrefix_8 : GUniformPrefix 8 (2066666666666,2066666666674) := by
  have h := gUniformPrefix_step (n:=7) (k:=1) (a:=3) (b:=3)
    (B:=(1666666666666,1666666666673)) (C:=(2066666666666,2066666666674)) gUniformPrefix_7 gUniformBlockCertificate_006
  exact h

end TwinJacobsthal
