import TwinJacobsthal.GUniformCertificate047

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Untrusted factorization proposals; every entry is checked below. -/
def gUniformRows_048 : List (List ℕ) := [
  [], [7, 7, 17], [], [5, 167], [], [], [], [839], [], [29, 29], [], [], [], [5, 13, 13], [], [7, 11, 11],
  [], [], [], [23, 37], [], [853], [], [], [], [857], [], [859], [], [], [], [863],
  [], [5, 173], [], [], [], [11, 79], [], [13, 67], [], [], [], [5, 5, 5, 7], [], [877], [], [],
  [], [881], [], [883], [], [], [], [887], [], [7, 127], [], [], [], [19, 47], [], [5, 179]
]

/-- Factorization, directed sum, and both endpoint inequalities are kernel checked. -/
theorem gUniformBlockCertificate_048 :
    gUniformRows_048.length=64 ∧
    gFactorRowsRun 832 gUniformRows_048 (6866304222914,6866304223746)=some (6938979113210,6938979114106) ∧
    GUniformErrorCell 832 (832+64) 10 10 (6866304222914,6866304223746) (6938979113210,6938979114106) := by
  decide +kernel

/-- The checked block extends coverage of the entire real prefix. -/
theorem gUniformPrefix_896 : GUniformPrefix 896 (6938979113210,6938979114106) := by
  have h := gUniformPrefix_step (n:=832) (k:=64) (a:=10) (b:=10)
    (B:=(6866304222914,6866304223746)) (C:=(6938979113210,6938979114106)) gUniformPrefix_832 gUniformBlockCertificate_048
  exact h

end TwinJacobsthal
