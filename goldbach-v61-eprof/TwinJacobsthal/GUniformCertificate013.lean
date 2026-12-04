import TwinJacobsthal.GUniformCertificate012

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Untrusted factorization proposals; every entry is checked below. -/
def gUniformRows_013 : List (List ℕ) := [
  []
]

/-- Factorization, directed sum, and both endpoint inequalities are kernel checked. -/
theorem gUniformBlockCertificate_013 :
    gUniformRows_013.length=1 ∧
    gFactorRowsRun 14 gUniformRows_013 (2470707070706,2470707070720)=some (2470707070706,2470707070721) ∧
    GUniformErrorCell 14 (14+1) 4 4 (2470707070706,2470707070720) (2470707070706,2470707070721) := by
  decide +kernel

/-- The checked block extends coverage of the entire real prefix. -/
theorem gUniformPrefix_15 : GUniformPrefix 15 (2470707070706,2470707070721) := by
  have h := gUniformPrefix_step (n:=14) (k:=1) (a:=4) (b:=4)
    (B:=(2470707070706,2470707070720)) (C:=(2470707070706,2470707070721)) gUniformPrefix_14 gUniformBlockCertificate_013
  exact h

end TwinJacobsthal
