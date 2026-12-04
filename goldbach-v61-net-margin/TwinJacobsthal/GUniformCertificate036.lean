import TwinJacobsthal.GUniformCertificate035

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Untrusted factorization proposals; every entry is checked below. -/
def gUniformRows_036 : List (List ℕ) := [
  [], [11, 19], [], [211], [], [], [], [5, 43], [], [7, 31], [], [], [], [13, 17], [], [223]
]

/-- Factorization, directed sum, and both endpoint inequalities are kernel checked. -/
theorem gUniformBlockCertificate_036 :
    gUniformRows_036.length=16 ∧
    gFactorRowsRun 208 gUniformRows_036 (5083480042605,5083480042813)=some (5212591941540,5212591941764) ∧
    GUniformErrorCell 208 (208+16) 8 8 (5083480042605,5083480042813) (5212591941540,5212591941764) := by
  decide +kernel

/-- The checked block extends coverage of the entire real prefix. -/
theorem gUniformPrefix_224 : GUniformPrefix 224 (5212591941540,5212591941764) := by
  have h := gUniformPrefix_step (n:=208) (k:=16) (a:=8) (b:=8)
    (B:=(5083480042605,5083480042813)) (C:=(5212591941540,5212591941764)) gUniformPrefix_208 gUniformBlockCertificate_036
  exact h

end TwinJacobsthal
