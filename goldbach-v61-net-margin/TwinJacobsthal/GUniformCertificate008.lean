import TwinJacobsthal.GUniformCertificate007

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Untrusted factorization proposals; every entry is checked below. -/
def gUniformRows_008 : List (List ℕ) := [
  []
]

/-- Factorization, directed sum, and both endpoint inequalities are kernel checked. -/
theorem gUniformBlockCertificate_008 :
    gUniformRows_008.length=1 ∧
    gFactorRowsRun 9 gUniformRows_008 (2066666666666,2066666666675)=some (2066666666666,2066666666676) ∧
    GUniformErrorCell 9 (9+1) 4 4 (2066666666666,2066666666675) (2066666666666,2066666666676) := by
  decide +kernel

/-- The checked block extends coverage of the entire real prefix. -/
theorem gUniformPrefix_10 : GUniformPrefix 10 (2066666666666,2066666666676) := by
  have h := gUniformPrefix_step (n:=9) (k:=1) (a:=4) (b:=4)
    (B:=(2066666666666,2066666666675)) (C:=(2066666666666,2066666666676)) gUniformPrefix_9 gUniformBlockCertificate_008
  exact h

end TwinJacobsthal
