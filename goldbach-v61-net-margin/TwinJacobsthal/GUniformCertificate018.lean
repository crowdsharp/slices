import TwinJacobsthal.GUniformCertificate017

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Untrusted factorization proposals; every entry is checked below. -/
def gUniformRows_018 : List (List ℕ) := [
  [], [29], [], [31]
]

/-- Factorization, directed sum, and both endpoint inequalities are kernel checked. -/
theorem gUniformBlockCertificate_018 :
    gUniformRows_018.length=4 ∧
    gFactorRowsRun 28 gUniformRows_018 (2816925558100,2816925558128)=some (2959965149415,2959965149447) ∧
    GUniformErrorCell 28 (28+4) 5 5 (2816925558100,2816925558128) (2959965149415,2959965149447) := by
  decide +kernel

/-- The checked block extends coverage of the entire real prefix. -/
theorem gUniformPrefix_32 : GUniformPrefix 32 (2959965149415,2959965149447) := by
  have h := gUniformPrefix_step (n:=28) (k:=4) (a:=5) (b:=5)
    (B:=(2816925558100,2816925558128)) (C:=(2959965149415,2959965149447)) gUniformPrefix_28 gUniformBlockCertificate_018
  exact h

end TwinJacobsthal
