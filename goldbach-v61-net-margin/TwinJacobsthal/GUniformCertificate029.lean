import TwinJacobsthal.GUniformCertificate028

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Untrusted factorization proposals; every entry is checked below. -/
def gUniformRows_029 : List (List ℕ) := [
  [], [97], [], [], [], [101], [], [103], [], [], [], [107], [], [109], [], []
]

/-- Factorization, directed sum, and both endpoint inequalities are kernel checked. -/
theorem gUniformBlockCertificate_029 :
    gUniformRows_029.length=16 ∧
    gFactorRowsRun 96 gUniformRows_029 (4296357701665,4296357701761)=some (4395153541475,4395153541587) ∧
    GUniformErrorCell 96 (96+16) 7 7 (4296357701665,4296357701761) (4395153541475,4395153541587) := by
  decide +kernel

/-- The checked block extends coverage of the entire real prefix. -/
theorem gUniformPrefix_112 : GUniformPrefix 112 (4395153541475,4395153541587) := by
  have h := gUniformPrefix_step (n:=96) (k:=16) (a:=7) (b:=7)
    (B:=(4296357701665,4296357701761)) (C:=(4395153541475,4395153541587)) gUniformPrefix_96 gUniformBlockCertificate_029
  exact h

end TwinJacobsthal
