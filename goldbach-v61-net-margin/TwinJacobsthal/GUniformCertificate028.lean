import TwinJacobsthal.GUniformCertificate027

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Untrusted factorization proposals; every entry is checked below. -/
def gUniformRows_028 : List (List ℕ) := [
  [], [], [], [83], [], [5, 17], [], [], [], [89], [], [7, 13], [], [], [], [5, 19]
]

/-- Factorization, directed sum, and both endpoint inequalities are kernel checked. -/
theorem gUniformBlockCertificate_028 :
    gUniformRows_028.length=16 ∧
    gFactorRowsRun 80 gUniformRows_028 (4008630303730,4008630303810)=some (4296357701665,4296357701761) ∧
    GUniformErrorCell 80 (80+16) 7 7 (4008630303730,4008630303810) (4296357701665,4296357701761) := by
  decide +kernel

/-- The checked block extends coverage of the entire real prefix. -/
theorem gUniformPrefix_96 : GUniformPrefix 96 (4296357701665,4296357701761) := by
  have h := gUniformPrefix_step (n:=80) (k:=16) (a:=7) (b:=7)
    (B:=(4008630303730,4008630303810)) (C:=(4296357701665,4296357701761)) gUniformPrefix_80 gUniformBlockCertificate_028
  exact h

end TwinJacobsthal
