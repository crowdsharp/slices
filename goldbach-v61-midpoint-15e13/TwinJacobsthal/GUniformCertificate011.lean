import TwinJacobsthal.GUniformCertificate010

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Untrusted factorization proposals; every entry is checked below. -/
def gUniformRows_011 : List (List ℕ) := [
  []
]

/-- Factorization, directed sum, and both endpoint inequalities are kernel checked. -/
theorem gUniformBlockCertificate_011 :
    gUniformRows_011.length=1 ∧
    gFactorRowsRun 12 gUniformRows_011 (2288888888888,2288888888900)=some (2288888888888,2288888888901) ∧
    GUniformErrorCell 12 (12+1) 4 4 (2288888888888,2288888888900) (2288888888888,2288888888901) := by
  decide +kernel

/-- The checked block extends coverage of the entire real prefix. -/
theorem gUniformPrefix_13 : GUniformPrefix 13 (2288888888888,2288888888901) := by
  have h := gUniformPrefix_step (n:=12) (k:=1) (a:=4) (b:=4)
    (B:=(2288888888888,2288888888900)) (C:=(2288888888888,2288888888901)) gUniformPrefix_12 gUniformBlockCertificate_011
  exact h

end TwinJacobsthal
