import TwinJacobsthal.GUniformCertificate023

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Untrusted factorization proposals; every entry is checked below. -/
def gUniformRows_024 : List (List ℕ) := [
  [], [53], [], [5, 11]
]

/-- Factorization, directed sum, and both endpoint inequalities are kernel checked. -/
theorem gUniformBlockCertificate_024 :
    gUniformRows_024.length=4 ∧
    gFactorRowsRun 52 gUniformRows_024 (3428281656753,3428281656805)=some (3615645491175,3615645491231) ∧
    GUniformErrorCell 52 (52+4) 6 6 (3428281656753,3428281656805) (3615645491175,3615645491231) := by
  decide +kernel

/-- The checked block extends coverage of the entire real prefix. -/
theorem gUniformPrefix_56 : GUniformPrefix 56 (3615645491175,3615645491231) := by
  have h := gUniformPrefix_step (n:=52) (k:=4) (a:=6) (b:=6)
    (B:=(3428281656753,3428281656805)) (C:=(3615645491175,3615645491231)) gUniformPrefix_52 gUniformBlockCertificate_024
  exact h

end TwinJacobsthal
