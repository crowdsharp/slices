import TwinJacobsthal.GUniformCertificate030

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Untrusted factorization proposals; every entry is checked below. -/
def gUniformRows_031 : List (List ℕ) := [
  [], [], [], [131], [], [7, 19], [], [], [], [137], [], [139], [], [], [], [11, 13]
]

/-- Factorization, directed sum, and both endpoint inequalities are kernel checked. -/
theorem gUniformBlockCertificate_031 :
    gUniformRows_031.length=16 ∧
    gFactorRowsRun 128 gUniformRows_031 (4545996956318,4545996956446)=some (4678377051178,4678377051322) ∧
    GUniformErrorCell 128 (128+16) 7 8 (4545996956318,4545996956446) (4678377051178,4678377051322) := by
  decide +kernel

/-- The checked block extends coverage of the entire real prefix. -/
theorem gUniformPrefix_144 : GUniformPrefix 144 (4678377051178,4678377051322) := by
  have h := gUniformPrefix_step (n:=128) (k:=16) (a:=7) (b:=8)
    (B:=(4545996956318,4545996956446)) (C:=(4678377051178,4678377051322)) gUniformPrefix_128 gUniformBlockCertificate_031
  exact h

end TwinJacobsthal
