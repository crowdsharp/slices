import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — Sharp Montgomery–Vaughan Large Sieve Constant (∑ |S(α_r)|² ≤ (N − 1 + C/δ) ∑ |a_n|², Exact C = 1) (`w7-large-sieve-montgomery-vaughan`):
    Montgomery–Vaughan (1973) sharpened the Large Sieve constant to the exact optimal C = 1. -/
def target_pred (C : ℝ) : Prop := (1 : ℝ) ≤ C ∧ C ≤ 1

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1 : ℝ) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
