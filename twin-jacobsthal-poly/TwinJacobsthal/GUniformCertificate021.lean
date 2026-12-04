import TwinJacobsthal.GUniformCertificate020

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Untrusted factorization proposals; every entry is checked below. -/
def gUniformRows_021 : List (List ℕ) := [
  [], [41], [], [43]
]

/-- Factorization, directed sum, and both endpoint inequalities are kernel checked. -/
theorem gUniformBlockCertificate_021 :
    gUniformRows_021.length=4 ∧
    gFactorRowsRun 40 gUniformRows_021 (3283774673223,3283774673263)=some (3383837212309,3383837212353) ∧
    GUniformErrorCell 40 (40+4) 6 6 (3283774673223,3283774673263) (3383837212309,3383837212353) := by
  decide +kernel

/-- The checked block extends coverage of the entire real prefix. -/
theorem gUniformPrefix_44 : GUniformPrefix 44 (3383837212309,3383837212353) := by
  have h := gUniformPrefix_step (n:=40) (k:=4) (a:=6) (b:=6)
    (B:=(3283774673223,3283774673263)) (C:=(3383837212309,3383837212353)) gUniformPrefix_40 gUniformBlockCertificate_021
  exact h

end TwinJacobsthal
