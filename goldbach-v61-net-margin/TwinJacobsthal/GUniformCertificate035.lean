import TwinJacobsthal.GUniformCertificate034

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Untrusted factorization proposals; every entry is checked below. -/
def gUniformRows_035 : List (List ℕ) := [
  [], [193], [], [], [], [197], [], [199], [], [], [], [7, 29], [], [5, 41], [], []
]

/-- Factorization, directed sum, and both endpoint inequalities are kernel checked. -/
theorem gUniformBlockCertificate_035 :
    gUniformRows_035.length=16 ∧
    gFactorRowsRun 192 gUniformRows_035 (4988782480081,4988782480273)=some (5083480042605,5083480042813) ∧
    GUniformErrorCell 192 (192+16) 8 8 (4988782480081,4988782480273) (5083480042605,5083480042813) := by
  decide +kernel

/-- The checked block extends coverage of the entire real prefix. -/
theorem gUniformPrefix_208 : GUniformPrefix 208 (5083480042605,5083480042813) := by
  have h := gUniformPrefix_step (n:=192) (k:=16) (a:=8) (b:=8)
    (B:=(4988782480081,4988782480273)) (C:=(5083480042605,5083480042813)) gUniformPrefix_192 gUniformBlockCertificate_035
  exact h

end TwinJacobsthal
