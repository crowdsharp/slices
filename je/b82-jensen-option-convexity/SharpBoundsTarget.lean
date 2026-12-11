import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Jensen convexity bound for European call payoffs: `C * max ((a+b)/2 - K) 0 ≤ (max (a-K) 0 + max (b-K) 0) / 2` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ a b K : ℝ, C * max ((a + b) / 2 - K) 0 ≤ (max (a - K) 0 + max (b - K) 0) / 2

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (1 : ℝ) := by
  intro a b K
  rw [one_mul]
  refine max_le ?_ ?_
  · linarith [le_max_left (a-K) 0, le_max_left (b-K) 0]
  · linarith [le_max_right (a-K) 0, le_max_right (b-K) 0]

end SharpBounds

#print axioms SharpBounds.target_bound
