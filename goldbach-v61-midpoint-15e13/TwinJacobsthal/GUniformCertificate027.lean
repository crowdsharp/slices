import TwinJacobsthal.GUniformCertificate026

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Untrusted factorization proposals; every entry is checked below. -/
def gUniformRows_027 : List (List ℕ) := [
  [], [5, 13], [], [67], [], [], [], [71], [], [73], [], [], [], [7, 11], [], [79]
]

/-- Factorization, directed sum, and both endpoint inequalities are kernel checked. -/
theorem gUniformBlockCertificate_027 :
    gUniformRows_027.length=16 ∧
    gFactorRowsRun 64 gUniformRows_027 (3684631515557,3684631515621)=some (4008630303730,4008630303810) ∧
    GUniformErrorCell 64 (64+16) 6 7 (3684631515557,3684631515621) (4008630303730,4008630303810) := by
  decide +kernel

/-- The checked block extends coverage of the entire real prefix. -/
theorem gUniformPrefix_80 : GUniformPrefix 80 (4008630303730,4008630303810) := by
  have h := gUniformPrefix_step (n:=64) (k:=16) (a:=6) (b:=7)
    (B:=(3684631515557,3684631515621)) (C:=(4008630303730,4008630303810)) gUniformPrefix_64 gUniformBlockCertificate_027
  exact h

end TwinJacobsthal
