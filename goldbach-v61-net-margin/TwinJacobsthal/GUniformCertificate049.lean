import TwinJacobsthal.GUniformCertificate048

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Untrusted factorization proposals; every entry is checked below. -/
def gUniformRows_049 : List (List ℕ) := [
  [], [], [], [29, 31], [], [17, 53], [], [], [], [5, 181], [], [907], [], [], [], [911],
  [], [11, 83], [], [], [], [7, 131], [], [919], [], [], [], [13, 71], [], [5, 5, 37], [], [],
  [], [929], [], [7, 7, 19], [], [], [], [5, 11, 17], [], [937], [], [], [], [941], [], [23, 41],
  [], [], [], [947], [], [13, 73], [], [], [], [953], [], [5, 191], [], [], [], [7, 137]
]

/-- Factorization, directed sum, and both endpoint inequalities are kernel checked. -/
theorem gUniformBlockCertificate_049 :
    gUniformRows_049.length=64 ∧
    gFactorRowsRun 896 gUniformRows_049 (6938979113210,6938979114106)=some (7033700260296,7033700261256) ∧
    GUniformErrorCell 896 (896+64) 10 10 (6938979113210,6938979114106) (7033700260296,7033700261256) := by
  decide +kernel

/-- The checked block extends coverage of the entire real prefix. -/
theorem gUniformPrefix_960 : GUniformPrefix 960 (7033700260296,7033700261256) := by
  have h := gUniformPrefix_step (n:=896) (k:=64) (a:=10) (b:=10)
    (B:=(6938979113210,6938979114106)) (C:=(7033700260296,7033700261256)) gUniformPrefix_896 gUniformBlockCertificate_049
  exact h

end TwinJacobsthal
