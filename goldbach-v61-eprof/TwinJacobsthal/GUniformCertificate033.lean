import TwinJacobsthal.GUniformCertificate032

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Untrusted factorization proposals; every entry is checked below. -/
def gUniformRows_033 : List (List ℕ) := [
  [], [7, 23], [], [163], [], [], [], [167], [], [13, 13], [], [], [], [173], [], [5, 5, 7]
]

/-- Factorization, directed sum, and both endpoint inequalities are kernel checked. -/
theorem gUniformBlockCertificate_033 :
    gUniformRows_033.length=16 ∧
    gFactorRowsRun 160 gUniformRows_033 (4813668265494,4813668265654)=some (4888002982390,4888002982566) ∧
    GUniformErrorCell 160 (160+16) 8 8 (4813668265494,4813668265654) (4888002982390,4888002982566) := by
  decide +kernel

/-- The checked block extends coverage of the entire real prefix. -/
theorem gUniformPrefix_176 : GUniformPrefix 176 (4888002982390,4888002982566) := by
  have h := gUniformPrefix_step (n:=160) (k:=16) (a:=8) (b:=8)
    (B:=(4813668265494,4813668265654)) (C:=(4888002982390,4888002982566)) gUniformPrefix_160 gUniformBlockCertificate_033
  exact h

end TwinJacobsthal
