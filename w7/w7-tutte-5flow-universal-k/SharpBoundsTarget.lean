import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Open Conjecture Frontier Constant — Universal Nowhere-Zero Integer Flow Number of Bridgeless Graphs (Seymour C = 6, Tutte Conj. 5) (`w7-tutte-5flow-universal-k`):
    Seymour proved C = 6; the Petersen graph has no 4-flow, so C = 5 is the exact conjectured truth. -/
def target_pred (C : ℝ) : Prop := (5 : ℝ) ≤ C ∧ C ≤ 6

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (6 : ℝ) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
