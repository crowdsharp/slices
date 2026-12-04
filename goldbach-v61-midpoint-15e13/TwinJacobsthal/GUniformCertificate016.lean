import TwinJacobsthal.GUniformCertificate015

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Untrusted factorization proposals; every entry is checked below. -/
def gUniformRows_016 : List (List ℕ) := [
  [], [], [], [23]
]

/-- Factorization, directed sum, and both endpoint inequalities are kernel checked. -/
theorem gUniformBlockCertificate_016 :
    gUniformRows_016.length=4 ∧
    gFactorRowsRun 20 gUniformRows_016 (2721687462862,2721687462882)=some (2816925558100,2816925558124) ∧
    GUniformErrorCell 20 (20+4) 5 5 (2721687462862,2721687462882) (2816925558100,2816925558124) := by
  decide +kernel

/-- The checked block extends coverage of the entire real prefix. -/
theorem gUniformPrefix_24 : GUniformPrefix 24 (2816925558100,2816925558124) := by
  have h := gUniformPrefix_step (n:=20) (k:=4) (a:=5) (b:=5)
    (B:=(2721687462862,2721687462882)) (C:=(2816925558100,2816925558124)) gUniformPrefix_20 gUniformBlockCertificate_016
  exact h

end TwinJacobsthal
