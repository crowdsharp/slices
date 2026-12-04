import TwinJacobsthal.GUniformCertificate031

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Untrusted factorization proposals; every entry is checked below. -/
def gUniformRows_032 : List (List ℕ) := [
  [], [5, 29], [], [], [], [149], [], [151], [], [], [], [5, 31], [], [157], [], []
]

/-- Factorization, directed sum, and both endpoint inequalities are kernel checked. -/
theorem gUniformBlockCertificate_032 :
    gUniformRows_032.length=16 ∧
    gFactorRowsRun 144 gUniformRows_032 (4678377051178,4678377051322)=some (4813668265494,4813668265654) ∧
    GUniformErrorCell 144 (144+16) 8 8 (4678377051178,4678377051322) (4813668265494,4813668265654) := by
  decide +kernel

/-- The checked block extends coverage of the entire real prefix. -/
theorem gUniformPrefix_160 : GUniformPrefix 160 (4813668265494,4813668265654) := by
  have h := gUniformPrefix_step (n:=144) (k:=16) (a:=8) (b:=8)
    (B:=(4678377051178,4678377051322)) (C:=(4813668265494,4813668265654)) gUniformPrefix_144 gUniformBlockCertificate_032
  exact h

end TwinJacobsthal
