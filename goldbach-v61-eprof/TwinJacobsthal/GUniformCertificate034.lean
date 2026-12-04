import TwinJacobsthal.GUniformCertificate033

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Untrusted factorization proposals; every entry is checked below. -/
def gUniformRows_034 : List (List ℕ) := [
  [], [], [], [179], [], [181], [], [], [], [5, 37], [], [11, 17], [], [], [], [191]
]

/-- Factorization, directed sum, and both endpoint inequalities are kernel checked. -/
theorem gUniformBlockCertificate_034 :
    gUniformRows_034.length=16 ∧
    gFactorRowsRun 176 gUniformRows_034 (4888002982390,4888002982566)=some (4988782480081,4988782480273) ∧
    GUniformErrorCell 176 (176+16) 8 8 (4888002982390,4888002982566) (4988782480081,4988782480273) := by
  decide +kernel

/-- The checked block extends coverage of the entire real prefix. -/
theorem gUniformPrefix_192 : GUniformPrefix 192 (4988782480081,4988782480273) := by
  have h := gUniformPrefix_step (n:=176) (k:=16) (a:=8) (b:=8)
    (B:=(4888002982390,4888002982566)) (C:=(4988782480081,4988782480273)) gUniformPrefix_176 gUniformBlockCertificate_034
  exact h

end TwinJacobsthal
