import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — BSG Dense-Subset Size Exponent (|A'| ≫ K^{-C} |A|, Schoen 2015 Exact C = 1) (`w7-bsg-schoen-subset-exp`):
    Schoen (2015) sharpened the BSG subset-size loss from K^{-2} down to the optimal exponent C = 1 (up to log factors). -/
def target_pred (C : ℝ) : Prop := (1 : ℝ) ≤ C ∧ C ≤ 2

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1 : ℝ) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
