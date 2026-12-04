import TwinJacobsthal.GUniformCertificate042

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Untrusted factorization proposals; every entry is checked below. -/
def gUniformRows_043 : List (List ℕ) := [
  [], [], [], [5, 103], [], [11, 47], [], [], [], [521], [], [523], [], [], [], [17, 31],
  [], [23, 23], [], [], [], [13, 41], [], [5, 107], [], [], [], [7, 7, 11], [], [541], [], [],
  [], [5, 109], [], [547], [], [], [], [19, 29], [], [7, 79], [], [], [], [557], [], [13, 43],
  [], [], [], [563], [], [5, 113], [], [], [], [569], [], [571], [], [], [], [5, 5, 23]
]

/-- Factorization, directed sum, and both endpoint inequalities are kernel checked. -/
theorem gUniformBlockCertificate_043 :
    gUniformRows_043.length=64 ∧
    gFactorRowsRun 512 gUniformRows_043 (6215465865032,6215465865544)=some (6351491588221,6351491588797) ∧
    GUniformErrorCell 512 (512+64) 9 10 (6215465865032,6215465865544) (6351491588221,6351491588797) := by
  decide +kernel

/-- The checked block extends coverage of the entire real prefix. -/
theorem gUniformPrefix_576 : GUniformPrefix 576 (6351491588221,6351491588797) := by
  have h := gUniformPrefix_step (n:=512) (k:=64) (a:=9) (b:=10)
    (B:=(6215465865032,6215465865544)) (C:=(6351491588221,6351491588797)) gUniformPrefix_512 gUniformBlockCertificate_043
  exact h

end TwinJacobsthal
