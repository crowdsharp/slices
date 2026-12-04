import TwinJacobsthal.GUniformCertificate021

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Untrusted factorization proposals; every entry is checked below. -/
def gUniformRows_022 : List (List ℕ) := [
  [], [], [], [47]
]

/-- Factorization, directed sum, and both endpoint inequalities are kernel checked. -/
theorem gUniformBlockCertificate_022 :
    gUniformRows_022.length=4 ∧
    gFactorRowsRun 44 gUniformRows_022 (3383837212309,3383837212353)=some (3428281656753,3428281656801) ∧
    GUniformErrorCell 44 (44+4) 6 6 (3383837212309,3383837212353) (3428281656753,3428281656801) := by
  decide +kernel

/-- The checked block extends coverage of the entire real prefix. -/
theorem gUniformPrefix_48 : GUniformPrefix 48 (3428281656753,3428281656801) := by
  have h := gUniformPrefix_step (n:=44) (k:=4) (a:=6) (b:=6)
    (B:=(3383837212309,3383837212353)) (C:=(3428281656753,3428281656801)) gUniformPrefix_44 gUniformBlockCertificate_022
  exact h

end TwinJacobsthal
