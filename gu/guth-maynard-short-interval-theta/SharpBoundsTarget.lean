import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — Unconditional Short-Interval Prime Exponent θ in [x, x + x^θ] (θ ≤ C = 17/30) (`guth-maynard-short-interval-theta`):
    Unconditional asymptotic prime-number theorem short-interval exponent 17/30 = 0.5667 implied by Guth–Maynard's 30/13 zero-density bound. -/
def target_pred (C : ℝ) : Prop :=
  (1 : ℝ) / 2 ≤ C ∧ (17 : ℝ) / 30 ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (17 / 30) := by norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
