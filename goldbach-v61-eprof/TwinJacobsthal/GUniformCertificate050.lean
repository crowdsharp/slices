import TwinJacobsthal.GUniformCertificate049

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Untrusted factorization proposals; every entry is checked below. -/
def gUniformRows_050 : List (List ℕ) := [
  [], [31, 31], [], [], [], [5, 193], [], [967], [], [], [], [971], [], [7, 139], [], [],
  [], [977], [], [11, 89], [], [], [], [983], [], [5, 197], [], [], [], [23, 43], [], [991],
  [], [], [], [5, 199], [], [997], [], [], [], [7, 11, 13], [], [17, 59], [], [], [], [19, 53],
  [], [1009], [], [], [], [1013], [], [5, 7, 29], [], [], [], [1019], [], [1021], [], []
]

/-- Factorization, directed sum, and both endpoint inequalities are kernel checked. -/
theorem gUniformBlockCertificate_050 :
    gUniformRows_050.length=64 ∧
    gFactorRowsRun 960 gUniformRows_050 (7033700260296,7033700261256)=some (7135239717252,7135239718276) ∧
    GUniformErrorCell 960 (960+64) 10 10 (7033700260296,7033700261256) (7135239717252,7135239718276) := by
  decide +kernel

/-- The checked block extends coverage of the entire real prefix. -/
theorem gUniformPrefix_1024 : GUniformPrefix 1024 (7135239717252,7135239718276) := by
  have h := gUniformPrefix_step (n:=960) (k:=64) (a:=10) (b:=10)
    (B:=(7033700260296,7033700261256)) (C:=(7135239717252,7135239718276)) gUniformPrefix_960 gUniformBlockCertificate_050
  exact h

end TwinJacobsthal
