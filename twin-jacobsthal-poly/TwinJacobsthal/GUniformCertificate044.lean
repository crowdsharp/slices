import TwinJacobsthal.GUniformCertificate043

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Untrusted factorization proposals; every entry is checked below. -/
def gUniformRows_044 : List (List ℕ) := [
  [], [577], [], [], [], [7, 83], [], [11, 53], [], [], [], [587], [], [19, 31], [], [],
  [], [593], [], [5, 7, 17], [], [], [], [599], [], [601], [], [], [], [5, 11, 11], [], [607],
  [], [], [], [13, 47], [], [613], [], [], [], [617], [], [619], [], [], [], [7, 89],
  [], [5, 5, 5, 5], [], [], [], [17, 37], [], [631], [], [], [], [5, 127], [], [7, 7, 13], [], []
]

/-- Factorization, directed sum, and both endpoint inequalities are kernel checked. -/
theorem gUniformBlockCertificate_044 :
    gUniformRows_044.length=64 ∧
    gFactorRowsRun 576 gUniformRows_044 (6351491588221,6351491588797)=some (6482536221204,6482536221844) ∧
    GUniformErrorCell 576 (576+64) 10 10 (6351491588221,6351491588797) (6482536221204,6482536221844) := by
  decide +kernel

/-- The checked block extends coverage of the entire real prefix. -/
theorem gUniformPrefix_640 : GUniformPrefix 640 (6482536221204,6482536221844) := by
  have h := gUniformPrefix_step (n:=576) (k:=64) (a:=10) (b:=10)
    (B:=(6351491588221,6351491588797)) (C:=(6482536221204,6482536221844)) gUniformPrefix_576 gUniformBlockCertificate_044
  exact h

end TwinJacobsthal
