import TwinJacobsthal.GUniformCertificate013

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Untrusted factorization proposals; every entry is checked below. -/
def gUniformRows_014 : List (List ℕ) := [
  []
]

/-- Factorization, directed sum, and both endpoint inequalities are kernel checked. -/
theorem gUniformBlockCertificate_014 :
    gUniformRows_014.length=1 ∧
    gFactorRowsRun 15 gUniformRows_014 (2470707070706,2470707070721)=some (2470707070706,2470707070722) ∧
    GUniformErrorCell 15 (15+1) 4 4 (2470707070706,2470707070721) (2470707070706,2470707070722) := by
  decide +kernel

/-- The checked block extends coverage of the entire real prefix. -/
theorem gUniformPrefix_16 : GUniformPrefix 16 (2470707070706,2470707070722) := by
  have h := gUniformPrefix_step (n:=15) (k:=1) (a:=4) (b:=4)
    (B:=(2470707070706,2470707070721)) (C:=(2470707070706,2470707070722)) gUniformPrefix_15 gUniformBlockCertificate_014
  exact h

end TwinJacobsthal
