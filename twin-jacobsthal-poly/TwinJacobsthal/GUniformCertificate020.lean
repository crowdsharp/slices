import TwinJacobsthal.GUniformCertificate019

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Untrusted factorization proposals; every entry is checked below. -/
def gUniformRows_020 : List (List ℕ) := [
  [], [37], [], []
]

/-- Factorization, directed sum, and both endpoint inequalities are kernel checked. -/
theorem gUniformBlockCertificate_020 :
    gUniformRows_020.length=4 ∧
    gFactorRowsRun 36 gUniformRows_020 (3226631816081,3226631816117)=some (3283774673223,3283774673263) ∧
    GUniformErrorCell 36 (36+4) 6 6 (3226631816081,3226631816117) (3283774673223,3283774673263) := by
  decide +kernel

/-- The checked block extends coverage of the entire real prefix. -/
theorem gUniformPrefix_40 : GUniformPrefix 40 (3283774673223,3283774673263) := by
  have h := gUniformPrefix_step (n:=36) (k:=4) (a:=6) (b:=6)
    (B:=(3226631816081,3226631816117)) (C:=(3283774673223,3283774673263)) gUniformPrefix_36 gUniformBlockCertificate_020
  exact h

end TwinJacobsthal
