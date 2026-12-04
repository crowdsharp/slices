import TwinJacobsthal.GUniformErrorCell

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Untrusted factorization proposals; every entry is checked below. -/
def gUniformRows_000 : List (List ℕ) := [
  []
]

/-- Factorization, directed sum, and both endpoint inequalities are kernel checked. -/
theorem gUniformBlockCertificate_000 :
    gUniformRows_000.length=1 ∧
    gFactorRowsRun 1 gUniformRows_000 (0,1)=some (1000000000000,1000000000002) ∧
    GUniformErrorCell 1 (1+1) 0 1 (0,1) (1000000000000,1000000000002) := by
  decide +kernel

/-- The checked block extends coverage of the entire real prefix. -/
theorem gUniformPrefix_2 : GUniformPrefix 2 (1000000000000,1000000000002) := by
  have h := gUniformPrefix_step (n:=1) (k:=1) (a:=0) (b:=1)
    (B:=(0,1)) (C:=(1000000000000,1000000000002)) gUniformPrefix_one gUniformBlockCertificate_000
  exact h

end TwinJacobsthal
