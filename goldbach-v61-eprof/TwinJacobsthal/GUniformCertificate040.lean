import TwinJacobsthal.GUniformCertificate039

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Untrusted factorization proposals; every entry is checked below. -/
def gUniformRows_040 : List (List ℕ) := [
  [], [], [], [17, 19], [], [5, 5, 13], [], [], [], [7, 47], [], [331], [], [], [], [5, 67],
  [], [337], [], [], [], [11, 31], [], [7, 7, 7], [], [], [], [347], [], [349], [], [],
  [], [353], [], [5, 71], [], [], [], [359], [], [19, 19], [], [], [], [5, 73], [], [367],
  [], [], [], [7, 53], [], [373], [], [], [], [13, 29], [], [379], [], [], [], [383]
]

/-- Factorization, directed sum, and both endpoint inequalities are kernel checked. -/
theorem gUniformBlockCertificate_040 :
    gUniformRows_040.length=64 ∧
    gFactorRowsRun 320 gUniformRows_040 (5589439112663,5589439112983)=some (5782333842819,5782333843203) ∧
    GUniformErrorCell 320 (320+64) 9 9 (5589439112663,5589439112983) (5782333842819,5782333843203) := by
  decide +kernel

/-- The checked block extends coverage of the entire real prefix. -/
theorem gUniformPrefix_384 : GUniformPrefix 384 (5782333842819,5782333843203) := by
  have h := gUniformPrefix_step (n:=320) (k:=64) (a:=9) (b:=9)
    (B:=(5589439112663,5589439112983)) (C:=(5782333842819,5782333843203)) gUniformPrefix_320 gUniformBlockCertificate_040
  exact h

end TwinJacobsthal
