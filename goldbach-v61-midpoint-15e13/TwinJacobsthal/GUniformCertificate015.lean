import TwinJacobsthal.GUniformCertificate014

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Untrusted factorization proposals; every entry is checked below. -/
def gUniformRows_015 : List (List ℕ) := [
  [], [17], [], [19]
]

/-- Factorization, directed sum, and both endpoint inequalities are kernel checked. -/
theorem gUniformBlockCertificate_015 :
    gUniformRows_015.length=4 ∧
    gFactorRowsRun 16 gUniformRows_015 (2470707070706,2470707070722)=some (2721687462862,2721687462882) ∧
    GUniformErrorCell 16 (16+4) 4 5 (2470707070706,2470707070722) (2721687462862,2721687462882) := by
  decide +kernel

/-- The checked block extends coverage of the entire real prefix. -/
theorem gUniformPrefix_20 : GUniformPrefix 20 (2721687462862,2721687462882) := by
  have h := gUniformPrefix_step (n:=16) (k:=4) (a:=4) (b:=5)
    (B:=(2470707070706,2470707070722)) (C:=(2721687462862,2721687462882)) gUniformPrefix_16 gUniformBlockCertificate_015
  exact h

end TwinJacobsthal
