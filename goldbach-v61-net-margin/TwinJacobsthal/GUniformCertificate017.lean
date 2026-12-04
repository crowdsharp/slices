import TwinJacobsthal.GUniformCertificate016

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Untrusted factorization proposals; every entry is checked below. -/
def gUniformRows_017 : List (List ℕ) := [
  [], [5, 5], [], []
]

/-- Factorization, directed sum, and both endpoint inequalities are kernel checked. -/
theorem gUniformBlockCertificate_017 :
    gUniformRows_017.length=4 ∧
    gFactorRowsRun 24 gUniformRows_017 (2816925558100,2816925558124)=some (2816925558100,2816925558128) ∧
    GUniformErrorCell 24 (24+4) 5 5 (2816925558100,2816925558124) (2816925558100,2816925558128) := by
  decide +kernel

/-- The checked block extends coverage of the entire real prefix. -/
theorem gUniformPrefix_28 : GUniformPrefix 28 (2816925558100,2816925558128) := by
  have h := gUniformPrefix_step (n:=24) (k:=4) (a:=5) (b:=5)
    (B:=(2816925558100,2816925558124)) (C:=(2816925558100,2816925558128)) gUniformPrefix_24 gUniformBlockCertificate_017
  exact h

end TwinJacobsthal
