import TwinJacobsthal.GUniformCertificate038

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Untrusted factorization proposals; every entry is checked below. -/
def gUniformRows_039 : List (List ℕ) := [
  [], [257], [], [7, 37], [], [], [], [263], [], [5, 53], [], [], [], [269], [], [271],
  [], [], [], [5, 5, 11], [], [277], [], [], [], [281], [], [283], [], [], [], [7, 41],
  [], [17, 17], [], [], [], [293], [], [5, 59], [], [], [], [13, 23], [], [7, 43], [], [],
  [], [5, 61], [], [307], [], [], [], [311], [], [313], [], [], [], [317], [], [11, 29]
]

/-- Factorization, directed sum, and both endpoint inequalities are kernel checked. -/
theorem gUniformBlockCertificate_039 :
    gUniformRows_039.length=64 ∧
    gFactorRowsRun 256 gUniformRows_039 (5335972584812,5335972585068)=some (5589439112663,5589439112983) ∧
    GUniformErrorCell 256 (256+64) 8 9 (5335972584812,5335972585068) (5589439112663,5589439112983) := by
  decide +kernel

/-- The checked block extends coverage of the entire real prefix. -/
theorem gUniformPrefix_320 : GUniformPrefix 320 (5589439112663,5589439112983) := by
  have h := gUniformPrefix_step (n:=256) (k:=64) (a:=8) (b:=9)
    (B:=(5335972584812,5335972585068)) (C:=(5589439112663,5589439112983)) gUniformPrefix_256 gUniformBlockCertificate_039
  exact h

end TwinJacobsthal
