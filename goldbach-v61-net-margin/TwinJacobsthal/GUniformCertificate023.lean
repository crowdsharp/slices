import TwinJacobsthal.GUniformCertificate022

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Untrusted factorization proposals; every entry is checked below. -/
def gUniformRows_023 : List (List ℕ) := [
  [], [7, 7], [], []
]

/-- Factorization, directed sum, and both endpoint inequalities are kernel checked. -/
theorem gUniformBlockCertificate_023 :
    gUniformRows_023.length=4 ∧
    gFactorRowsRun 48 gUniformRows_023 (3428281656753,3428281656801)=some (3428281656753,3428281656805) ∧
    GUniformErrorCell 48 (48+4) 6 6 (3428281656753,3428281656801) (3428281656753,3428281656805) := by
  decide +kernel

/-- The checked block extends coverage of the entire real prefix. -/
theorem gUniformPrefix_52 : GUniformPrefix 52 (3428281656753,3428281656805) := by
  have h := gUniformPrefix_step (n:=48) (k:=4) (a:=6) (b:=6)
    (B:=(3428281656753,3428281656801)) (C:=(3428281656753,3428281656805)) gUniformPrefix_48 gUniformBlockCertificate_023
  exact h

end TwinJacobsthal
