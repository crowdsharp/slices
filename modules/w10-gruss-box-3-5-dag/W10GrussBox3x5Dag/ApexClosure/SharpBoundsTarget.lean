import W10GrussBox3x5Dag.Specs
import W10GrussBox3x5Dag.BoxZeroToUpperVarianceQuarterWitness
import W10GrussBox3x5Dag.WeightedCenteredCovarianceIdentityAdapter
import W10GrussBox3x5Dag.WeightedCauchySchwarzCovarianceBoundWitness
import W10GrussBox3x5Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (w u v : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i ∧ 0 ≤ u i ∧ u i ≤ (3 : ℝ) ∧ 0 ≤ v i ∧ v i ≤ (5 : ℝ)) →
    (∑ i : Fin n, w i) = 1 →
    |(∑ i : Fin n, w i * u i * v i) - (∑ i : Fin n, w i * u i) * (∑ i : Fin n, w i * v i)| ≤ ((15 : ℝ) / (4 : ℝ))

example : target_conjecture = W10GrussBox3x5Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W10GrussBox3x5Dag.ReductionGate.reduction_gate_ok
    W10GrussBox3x5Dag.BoxZeroToUpperVarianceQuarterWitness.box_var_quarter_ok
    W10GrussBox3x5Dag.WeightedCenteredCovarianceIdentityAdapter.centered_cov_id_ok
    W10GrussBox3x5Dag.WeightedCauchySchwarzCovarianceBoundWitness.weighted_cs_cov_ok

end SharpBounds
