import TwinJacobsthal.GUniformCertificate036

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Untrusted factorization proposals; every entry is checked below. -/
def gUniformRows_037 : List (List ℕ) := [
  [], [], [], [227], [], [229], [], [], [], [233], [], [5, 47], [], [], [], [239]
]

/-- Factorization, directed sum, and both endpoint inequalities are kernel checked. -/
theorem gUniformBlockCertificate_037 :
    gUniformRows_037.length=16 ∧
    gFactorRowsRun 224 gUniformRows_037 (5212591941540,5212591941764)=some (5277017859967,5277017860207) ∧
    GUniformErrorCell 224 (224+16) 8 8 (5212591941540,5212591941764) (5277017859967,5277017860207) := by
  decide +kernel

/-- The checked block extends coverage of the entire real prefix. -/
theorem gUniformPrefix_240 : GUniformPrefix 240 (5277017859967,5277017860207) := by
  have h := gUniformPrefix_step (n:=224) (k:=16) (a:=8) (b:=8)
    (B:=(5212591941540,5212591941764)) (C:=(5277017859967,5277017860207)) gUniformPrefix_224 gUniformBlockCertificate_037
  exact h

end TwinJacobsthal
