import TwinJacobsthal.GUniformCertificate044

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Untrusted factorization proposals; every entry is checked below. -/
def gUniformRows_045 : List (List ℕ) := [
  [], [641], [], [643], [], [], [], [647], [], [11, 59], [], [], [], [653], [], [5, 131],
  [], [], [], [659], [], [661], [], [], [], [5, 7, 19], [], [23, 29], [], [], [], [11, 61],
  [], [673], [], [], [], [677], [], [7, 97], [], [], [], [683], [], [5, 137], [], [],
  [], [13, 53], [], [691], [], [], [], [5, 139], [], [17, 41], [], [], [], [701], [], [19, 37]
]

/-- Factorization, directed sum, and both endpoint inequalities are kernel checked. -/
theorem gUniformBlockCertificate_045 :
    gUniformRows_045.length=64 ∧
    gFactorRowsRun 640 gUniformRows_045 (6482536221204,6482536221844)=some (6628496428390,6628496429094) ∧
    GUniformErrorCell 640 (640+64) 10 10 (6482536221204,6482536221844) (6628496428390,6628496429094) := by
  decide +kernel

/-- The checked block extends coverage of the entire real prefix. -/
theorem gUniformPrefix_704 : GUniformPrefix 704 (6628496428390,6628496429094) := by
  have h := gUniformPrefix_step (n:=640) (k:=64) (a:=10) (b:=10)
    (B:=(6482536221204,6482536221844)) (C:=(6628496428390,6628496429094)) gUniformPrefix_640 gUniformBlockCertificate_045
  exact h

end TwinJacobsthal
