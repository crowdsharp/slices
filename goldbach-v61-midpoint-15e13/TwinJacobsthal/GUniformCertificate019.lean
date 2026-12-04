import TwinJacobsthal.GUniformCertificate018

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Untrusted factorization proposals; every entry is checked below. -/
def gUniformRows_019 : List (List ℕ) := [
  [], [], [], [5, 7]
]

/-- Factorization, directed sum, and both endpoint inequalities are kernel checked. -/
theorem gUniformBlockCertificate_019 :
    gUniformRows_019.length=4 ∧
    gFactorRowsRun 32 gUniformRows_019 (2959965149415,2959965149447)=some (3226631816081,3226631816117) ∧
    GUniformErrorCell 32 (32+4) 5 6 (2959965149415,2959965149447) (3226631816081,3226631816117) := by
  decide +kernel

/-- The checked block extends coverage of the entire real prefix. -/
theorem gUniformPrefix_36 : GUniformPrefix 36 (3226631816081,3226631816117) := by
  have h := gUniformPrefix_step (n:=32) (k:=4) (a:=5) (b:=6)
    (B:=(2959965149415,2959965149447)) (C:=(3226631816081,3226631816117)) gUniformPrefix_32 gUniformBlockCertificate_019
  exact h

end TwinJacobsthal
