import W10LasotaOpialN3Dag.Specs
import W10LasotaOpialN3Dag.ClampedPrefixTriangleStepBoundWitness
import W10LasotaOpialN3Dag.TriangularDoubleSumSquareIdentityWitness
import W10LasotaOpialN3Dag.FiniteDifferenceCauchySchwarzCeilingWitness
import W10LasotaOpialN3Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ x : ℕ → ℝ,
    x 0 = 0 →
    (∑ j ∈ Finset.range 3, |x j + x (j + 1)| * |x (j + 1) - x j|) ≤ (3 : ℝ) * (∑ j ∈ Finset.range 3, (x (j + 1) - x j) ^ 2)

example : target_conjecture = W10LasotaOpialN3Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W10LasotaOpialN3Dag.ReductionGate.reduction_gate_ok
    W10LasotaOpialN3Dag.ClampedPrefixTriangleStepBoundWitness.prefix_tri_step_ok
    W10LasotaOpialN3Dag.TriangularDoubleSumSquareIdentityWitness.tri_double_sum_sq_ok
    W10LasotaOpialN3Dag.FiniteDifferenceCauchySchwarzCeilingWitness.diff_cs_ceil_ok

end SharpBounds
