import TwinJacobsthal.GUniformCertificate011

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Untrusted factorization proposals; every entry is checked below. -/
def gUniformRows_012 : List (List ℕ) := [
  [13]
]

/-- Factorization, directed sum, and both endpoint inequalities are kernel checked. -/
theorem gUniformBlockCertificate_012 :
    gUniformRows_012.length=1 ∧
    gFactorRowsRun 13 gUniformRows_012 (2288888888888,2288888888901)=some (2470707070706,2470707070720) ∧
    GUniformErrorCell 13 (13+1) 4 4 (2288888888888,2288888888901) (2470707070706,2470707070720) := by
  decide +kernel

/-- The checked block extends coverage of the entire real prefix. -/
theorem gUniformPrefix_14 : GUniformPrefix 14 (2470707070706,2470707070720) := by
  have h := gUniformPrefix_step (n:=13) (k:=1) (a:=4) (b:=4)
    (B:=(2288888888888,2288888888901)) (C:=(2470707070706,2470707070720)) gUniformPrefix_13 gUniformBlockCertificate_012
  exact h

end TwinJacobsthal
