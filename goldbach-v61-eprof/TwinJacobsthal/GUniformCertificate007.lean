import TwinJacobsthal.GUniformCertificate006

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Untrusted factorization proposals; every entry is checked below. -/
def gUniformRows_007 : List (List ℕ) := [
  []
]

/-- Factorization, directed sum, and both endpoint inequalities are kernel checked. -/
theorem gUniformBlockCertificate_007 :
    gUniformRows_007.length=1 ∧
    gFactorRowsRun 8 gUniformRows_007 (2066666666666,2066666666674)=some (2066666666666,2066666666675) ∧
    GUniformErrorCell 8 (8+1) 3 4 (2066666666666,2066666666674) (2066666666666,2066666666675) := by
  decide +kernel

/-- The checked block extends coverage of the entire real prefix. -/
theorem gUniformPrefix_9 : GUniformPrefix 9 (2066666666666,2066666666675) := by
  have h := gUniformPrefix_step (n:=8) (k:=1) (a:=3) (b:=4)
    (B:=(2066666666666,2066666666674)) (C:=(2066666666666,2066666666675)) gUniformPrefix_8 gUniformBlockCertificate_007
  exact h

end TwinJacobsthal
