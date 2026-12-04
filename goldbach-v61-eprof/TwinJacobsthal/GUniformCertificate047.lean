import TwinJacobsthal.GUniformCertificate046

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Untrusted factorization proposals; every entry is checked below. -/
def gUniformRows_047 : List (List ℕ) := [
  [], [769], [], [], [], [773], [], [5, 5, 31], [], [], [], [19, 41], [], [11, 71], [], [],
  [], [5, 157], [], [787], [], [], [], [7, 113], [], [13, 61], [], [], [], [797], [], [17, 47],
  [], [], [], [11, 73], [], [5, 7, 23], [], [], [], [809], [], [811], [], [], [], [5, 163],
  [], [19, 43], [], [], [], [821], [], [823], [], [], [], [827], [], [829], [], []
]

/-- Factorization, directed sum, and both endpoint inequalities are kernel checked. -/
theorem gUniformBlockCertificate_047 :
    gUniformRows_047.length=64 ∧
    gFactorRowsRun 768 gUniformRows_047 (6755317873598,6755317874366)=some (6866304222914,6866304223746) ∧
    GUniformErrorCell 768 (768+64) 10 10 (6755317873598,6755317874366) (6866304222914,6866304223746) := by
  decide +kernel

/-- The checked block extends coverage of the entire real prefix. -/
theorem gUniformPrefix_832 : GUniformPrefix 832 (6866304222914,6866304223746) := by
  have h := gUniformPrefix_step (n:=768) (k:=64) (a:=10) (b:=10)
    (B:=(6755317873598,6755317874366)) (C:=(6866304222914,6866304223746)) gUniformPrefix_768 gUniformBlockCertificate_047
  exact h

end TwinJacobsthal
