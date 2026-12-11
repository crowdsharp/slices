import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Open Conjecture Frontier Constant — Proved Unweighted Correlation Order for Non-Pretentious 1-Bounded Multiplicative Functions (Halász C = 1) (`w8-elliott-boundedness-norm-1`):
    Halász (1968) proved k = 1; Tao (2016) proved logarithmic k = 2; unweighted k = 2 is open and subsumes 2-point Chowla. -/
def target_pred (C : ℝ) : Prop := (1 : ℝ) ≤ C ∧ C ≤ 2

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1 : ℝ) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
