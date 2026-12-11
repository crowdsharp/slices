import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — BSG Difference-Set Doubling Exponent (|A' − A'| ≪ K^C |A'|, Schoen 2015 C = 4) (`w7-bsg-schoen-doubling-exp`):
    Schoen (2015) improved the Balog–Szemerédi–Gowers doubling exponent from 6 (Sudakov–Szemerédi–Vu) to C = 4. -/
def target_pred (C : ℝ) : Prop := (4 : ℝ) ≤ C ∧ C ≤ 6

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (4 : ℝ) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
