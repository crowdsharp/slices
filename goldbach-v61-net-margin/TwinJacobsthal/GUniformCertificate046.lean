import TwinJacobsthal.GUniformCertificate045

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Untrusted factorization proposals; every entry is checked below. -/
def gUniformRows_046 : List (List ℕ) := [
  [], [], [], [7, 101], [], [709], [], [], [], [23, 31], [], [5, 11, 13], [], [], [], [719],
  [], [7, 103], [], [], [], [5, 5, 29], [], [727], [], [], [], [17, 43], [], [733], [], [],
  [], [11, 67], [], [739], [], [], [], [743], [], [5, 149], [], [], [], [7, 107], [], [751],
  [], [], [], [5, 151], [], [757], [], [], [], [761], [], [7, 109], [], [], [], [13, 59]
]

/-- Factorization, directed sum, and both endpoint inequalities are kernel checked. -/
theorem gUniformBlockCertificate_046 :
    gUniformRows_046.length=64 ∧
    gFactorRowsRun 704 gUniformRows_046 (6628496428390,6628496429094)=some (6755317873598,6755317874366) ∧
    GUniformErrorCell 704 (704+64) 10 10 (6628496428390,6628496429094) (6755317873598,6755317874366) := by
  decide +kernel

/-- The checked block extends coverage of the entire real prefix. -/
theorem gUniformPrefix_768 : GUniformPrefix 768 (6755317873598,6755317874366) := by
  have h := gUniformPrefix_step (n:=704) (k:=64) (a:=10) (b:=10)
    (B:=(6628496428390,6628496429094)) (C:=(6755317873598,6755317874366)) gUniformPrefix_704 gUniformBlockCertificate_046
  exact h

end TwinJacobsthal
