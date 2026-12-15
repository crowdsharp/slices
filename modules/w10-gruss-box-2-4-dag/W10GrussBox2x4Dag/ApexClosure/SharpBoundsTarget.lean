import W10GrussBox2x4Dag.Specs
import W10GrussBox2x4Dag.BoxZeroToUpperVarianceQuarterWitness
import W10GrussBox2x4Dag.WeightedCenteredCovarianceIdentityAdapter
import W10GrussBox2x4Dag.WeightedCauchySchwarzCovarianceBoundWitness
import W10GrussBox2x4Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (w u v : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i ∧ 0 ≤ u i ∧ u i ≤ (2 : ℝ) ∧ 0 ≤ v i ∧ v i ≤ (4 : ℝ)) →
    (∑ i : Fin n, w i) = 1 →
    |(∑ i : Fin n, w i * u i * v i) - (∑ i : Fin n, w i * u i) * (∑ i : Fin n, w i * v i)| ≤ (2 : ℝ)

example : target_conjecture = W10GrussBox2x4Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W10GrussBox2x4Dag.ReductionGate.reduction_gate_ok
    W10GrussBox2x4Dag.BoxZeroToUpperVarianceQuarterWitness.box_var_quarter_ok
    W10GrussBox2x4Dag.WeightedCenteredCovarianceIdentityAdapter.centered_cov_id_ok
    W10GrussBox2x4Dag.WeightedCauchySchwarzCovarianceBoundWitness.weighted_cs_cov_ok

end SharpBounds
