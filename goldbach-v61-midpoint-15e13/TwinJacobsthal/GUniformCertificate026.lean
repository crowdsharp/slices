import TwinJacobsthal.GUniformCertificate025

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Untrusted factorization proposals; every entry is checked below. -/
def gUniformRows_026 : List (List ℕ) := [
  [], [61], [], []
]

/-- Factorization, directed sum, and both endpoint inequalities are kernel checked. -/
theorem gUniformBlockCertificate_026 :
    gUniformRows_026.length=4 ∧
    gFactorRowsRun 60 gUniformRows_026 (3650733210473,3650733210533)=some (3684631515557,3684631515621) ∧
    GUniformErrorCell 60 (60+4) 6 6 (3650733210473,3650733210533) (3684631515557,3684631515621) := by
  decide +kernel

/-- The checked block extends coverage of the entire real prefix. -/
theorem gUniformPrefix_64 : GUniformPrefix 64 (3684631515557,3684631515621) := by
  have h := gUniformPrefix_step (n:=60) (k:=4) (a:=6) (b:=6)
    (B:=(3650733210473,3650733210533)) (C:=(3684631515557,3684631515621)) gUniformPrefix_60 gUniformBlockCertificate_026
  exact h

end TwinJacobsthal
