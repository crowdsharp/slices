import TwinJacobsthal.GUniformCertificate008

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Untrusted factorization proposals; every entry is checked below. -/
def gUniformRows_009 : List (List ℕ) := [
  []
]

/-- Factorization, directed sum, and both endpoint inequalities are kernel checked. -/
theorem gUniformBlockCertificate_009 :
    gUniformRows_009.length=1 ∧
    gFactorRowsRun 10 gUniformRows_009 (2066666666666,2066666666676)=some (2066666666666,2066666666677) ∧
    GUniformErrorCell 10 (10+1) 4 4 (2066666666666,2066666666676) (2066666666666,2066666666677) := by
  decide +kernel

/-- The checked block extends coverage of the entire real prefix. -/
theorem gUniformPrefix_11 : GUniformPrefix 11 (2066666666666,2066666666677) := by
  have h := gUniformPrefix_step (n:=10) (k:=1) (a:=4) (b:=4)
    (B:=(2066666666666,2066666666676)) (C:=(2066666666666,2066666666677)) gUniformPrefix_10 gUniformBlockCertificate_009
  exact h

end TwinJacobsthal
