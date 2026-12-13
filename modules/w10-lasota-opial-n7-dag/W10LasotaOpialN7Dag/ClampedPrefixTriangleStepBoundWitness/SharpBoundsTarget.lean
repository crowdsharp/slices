import W10LasotaOpialN7Dag.Specs
import Mathlib.Tactic.Linarith

namespace W10LasotaOpialN7Dag.ClampedPrefixTriangleStepBoundWitness

theorem prefix_tri_step_ok : Specs.ClampedPrefixTriangleStepBoundWitnessSpec := by
  intro x hzero j
  have prefix_bound (n : ℕ) : |x n| ≤ ∑ i ∈ Finset.range n, |x (i + 1) - x i| := by
    induction n with
    | zero => simp [hzero]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      calc
        |x (n + 1)| = |x n + (x (n + 1) - x n)| := congrArg abs (by ring)
        _ ≤ |x n| + |x (n + 1) - x n| := abs_add_le _ _
        _ ≤ _ := add_le_add ih le_rfl
  calc
    _ = |(x j + x j) + (x (j + 1) - x j)| := congrArg abs (by ring)
    _ ≤ |x j + x j| + |x (j + 1) - x j| := abs_add_le _ _
    _ ≤ _ := by linarith only [abs_add_le (x j) (x j), prefix_bound j]

#print axioms prefix_tri_step_ok
end W10LasotaOpialN7Dag.ClampedPrefixTriangleStepBoundWitness
