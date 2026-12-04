import TwinJacobsthal.GUniformCertificate041

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Untrusted factorization proposals; every entry is checked below. -/
def gUniformRows_042 : List (List ℕ) := [
  [], [449], [], [11, 41], [], [], [], [5, 7, 13], [], [457], [], [], [], [461], [], [463],
  [], [], [], [467], [], [7, 67], [], [], [], [11, 43], [], [5, 5, 19], [], [], [], [479],
  [], [13, 37], [], [], [], [5, 97], [], [487], [], [], [], [491], [], [17, 29], [], [],
  [], [7, 71], [], [499], [], [], [], [503], [], [5, 101], [], [], [], [509], [], [7, 73]
]

/-- Factorization, directed sum, and both endpoint inequalities are kernel checked. -/
theorem gUniformBlockCertificate_042 :
    gUniformRows_042.length=64 ∧
    gFactorRowsRun 448 gUniformRows_042 (6015571998249,6015571998697)=some (6215465865032,6215465865544) ∧
    GUniformErrorCell 448 (448+64) 9 9 (6015571998249,6015571998697) (6215465865032,6215465865544) := by
  decide +kernel

/-- The checked block extends coverage of the entire real prefix. -/
theorem gUniformPrefix_512 : GUniformPrefix 512 (6215465865032,6215465865544) := by
  have h := gUniformPrefix_step (n:=448) (k:=64) (a:=9) (b:=9)
    (B:=(6015571998249,6015571998697)) (C:=(6215465865032,6215465865544)) gUniformPrefix_448 gUniformBlockCertificate_042
  exact h

end TwinJacobsthal
