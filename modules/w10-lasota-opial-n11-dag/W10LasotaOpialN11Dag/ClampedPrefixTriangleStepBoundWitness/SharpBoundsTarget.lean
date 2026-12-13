import W10LasotaOpialN11Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W10LasotaOpialN11Dag.ClampedPrefixTriangleStepBoundWitness


theorem prefix_tri_step_ok : W10LasotaOpialN11Dag.Specs.ClampedPrefixTriangleStepBoundWitnessSpec := by
  intro x hx
  have prefixBound (m : ℕ) : |x m| ≤ ∑ i ∈ Finset.range m, |x (i + 1) - x i| := by
    induction m with
    | zero => simp [hx]
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hstep := abs_add_le (x m) (x (m + 1) - x m)
      rw [show x m + (x (m + 1) - x m) = x (m + 1) by ring] at hstep
      linarith only [hstep, ih]
  intro j
  have hnext := prefixBound (j + 1)
  rw [Finset.sum_range_succ] at hnext
  linarith only [abs_add_le (x j) (x (j + 1)), prefixBound j, hnext]

end W10LasotaOpialN11Dag.ClampedPrefixTriangleStepBoundWitness
