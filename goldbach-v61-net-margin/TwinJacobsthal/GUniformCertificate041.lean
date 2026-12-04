import TwinJacobsthal.GUniformCertificate040

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Untrusted factorization proposals; every entry is checked below. -/
def gUniformRows_041 : List (List ℕ) := [
  [], [5, 7, 11], [], [], [], [389], [], [17, 23], [], [], [], [5, 79], [], [397], [], [],
  [], [401], [], [13, 31], [], [], [], [11, 37], [], [409], [], [], [], [7, 59], [], [5, 83],
  [], [], [], [419], [], [421], [], [], [], [5, 5, 17], [], [7, 61], [], [], [], [431],
  [], [433], [], [], [], [19, 23], [], [439], [], [], [], [443], [], [5, 89], [], []
]

/-- Factorization, directed sum, and both endpoint inequalities are kernel checked. -/
theorem gUniformBlockCertificate_041 :
    gUniformRows_041.length=64 ∧
    gFactorRowsRun 384 gUniformRows_041 (5782333842819,5782333843203)=some (6015571998249,6015571998697) ∧
    GUniformErrorCell 384 (384+64) 9 9 (5782333842819,5782333843203) (6015571998249,6015571998697) := by
  decide +kernel

/-- The checked block extends coverage of the entire real prefix. -/
theorem gUniformPrefix_448 : GUniformPrefix 448 (6015571998249,6015571998697) := by
  have h := gUniformPrefix_step (n:=384) (k:=64) (a:=9) (b:=9)
    (B:=(5782333842819,5782333843203)) (C:=(6015571998249,6015571998697)) gUniformPrefix_384 gUniformBlockCertificate_041
  exact h

end TwinJacobsthal
