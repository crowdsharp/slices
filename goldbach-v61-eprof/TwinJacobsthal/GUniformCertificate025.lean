import TwinJacobsthal.GUniformCertificate024

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Untrusted factorization proposals; every entry is checked below. -/
def gUniformRows_025 : List (List ℕ) := [
  [], [], [], [59]
]

/-- Factorization, directed sum, and both endpoint inequalities are kernel checked. -/
theorem gUniformBlockCertificate_025 :
    gUniformRows_025.length=4 ∧
    gFactorRowsRun 56 gUniformRows_025 (3615645491175,3615645491231)=some (3650733210473,3650733210533) ∧
    GUniformErrorCell 56 (56+4) 6 6 (3615645491175,3615645491231) (3650733210473,3650733210533) := by
  decide +kernel

/-- The checked block extends coverage of the entire real prefix. -/
theorem gUniformPrefix_60 : GUniformPrefix 60 (3650733210473,3650733210533) := by
  have h := gUniformPrefix_step (n:=56) (k:=4) (a:=6) (b:=6)
    (B:=(3615645491175,3615645491231)) (C:=(3650733210473,3650733210533)) gUniformPrefix_56 gUniformBlockCertificate_025
  exact h

end TwinJacobsthal
