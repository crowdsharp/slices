import TwinJacobsthal.GUniformCertificate029

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Untrusted factorization proposals; every entry is checked below. -/
def gUniformRows_030 : List (List ℕ) := [
  [], [113], [], [5, 23], [], [], [], [7, 17], [], [11, 11], [], [], [], [5, 5, 5], [], [127]
]

/-- Factorization, directed sum, and both endpoint inequalities are kernel checked. -/
theorem gUniformBlockCertificate_030 :
    gUniformRows_030.length=16 ∧
    gFactorRowsRun 112 gUniformRows_030 (4395153541475,4395153541587)=some (4545996956318,4545996956446) ∧
    GUniformErrorCell 112 (112+16) 7 7 (4395153541475,4395153541587) (4545996956318,4545996956446) := by
  decide +kernel

/-- The checked block extends coverage of the entire real prefix. -/
theorem gUniformPrefix_128 : GUniformPrefix 128 (4545996956318,4545996956446) := by
  have h := gUniformPrefix_step (n:=112) (k:=16) (a:=7) (b:=7)
    (B:=(4395153541475,4395153541587)) (C:=(4545996956318,4545996956446)) gUniformPrefix_112 gUniformBlockCertificate_030
  exact h

end TwinJacobsthal
