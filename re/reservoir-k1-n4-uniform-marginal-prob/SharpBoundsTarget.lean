import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Single-Slot Streaming Reservoir Marginal Inclusion Probability at N = 4 (Pr[item 1 survives to t = 4] = 1/4) (`reservoir-k1-n4-uniform-marginal-prob`):
    Exact survival probability C = 1/4 for 1-slot reservoir sampling at N = 4. -/
def ReservoirK1N4UniformMarginalBound (C : ℝ) : Prop :=
  0 < C ∧
  ∀ N : ℕ, 1 ≤ N → N ≤ 4 →
    C * (N : ℝ) ≤ 4 * ∏ t ∈ Finset.Icc 2 N, (1 - 1 / (t : ℝ))

end SharpBounds

namespace SharpBounds
theorem target_bound : ReservoirK1N4UniformMarginalBound (1/4) := by
  refine ⟨by norm_num,?_⟩
  intro N lo hi
  have a : Finset.Icc 2 3 = ({2,3}:Finset ℕ) := by decide
  have b : Finset.Icc 2 4 = ({2,3,4}:Finset ℕ) := by decide
  interval_cases N <;> norm_num [a,b]
end SharpBounds

#print axioms SharpBounds.target_bound
