import TwinJacobsthal.GUniformCertificate009

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Untrusted factorization proposals; every entry is checked below. -/
def gUniformRows_010 : List (List ℕ) := [
  [11]
]

/-- Factorization, directed sum, and both endpoint inequalities are kernel checked. -/
theorem gUniformBlockCertificate_010 :
    gUniformRows_010.length=1 ∧
    gFactorRowsRun 11 gUniformRows_010 (2066666666666,2066666666677)=some (2288888888888,2288888888900) ∧
    GUniformErrorCell 11 (11+1) 4 4 (2066666666666,2066666666677) (2288888888888,2288888888900) := by
  decide +kernel

/-- The checked block extends coverage of the entire real prefix. -/
theorem gUniformPrefix_12 : GUniformPrefix 12 (2288888888888,2288888888900) := by
  have h := gUniformPrefix_step (n:=11) (k:=1) (a:=4) (b:=4)
    (B:=(2066666666666,2066666666677)) (C:=(2288888888888,2288888888900)) gUniformPrefix_11 gUniformBlockCertificate_010
  exact h

end TwinJacobsthal
