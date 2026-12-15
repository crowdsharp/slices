/- CrowdSharp Constructive Sub-DAG Sink Module: `W10GrussBox8x10Dag.ApexClosure`
   Role: Top-level .olean assembly sink importing W10GrussBox8x10Dag building blocks to close summit-w10-gruss-discrete-covariance-box-8-10
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import W10GrussBox8x10Dag.Specs
import W10GrussBox8x10Dag.BoxZeroToUpperVarianceQuarterWitness
import W10GrussBox8x10Dag.WeightedCenteredCovarianceIdentityAdapter
import W10GrussBox8x10Dag.WeightedCauchySchwarzCovarianceBoundWitness
import W10GrussBox8x10Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (w u v : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i ∧ 0 ≤ u i ∧ u i ≤ (8 : ℝ) ∧ 0 ≤ v i ∧ v i ≤ (10 : ℝ)) →
    (∑ i : Fin n, w i) = 1 →
    |(∑ i : Fin n, w i * u i * v i) - (∑ i : Fin n, w i * u i) * (∑ i : Fin n, w i * v i)| ≤ (20 : ℝ)

-- Prove `theorem target_theorem : target_conjecture := ...` by combining the verified upstream `W10GrussBox8x10Dag.*` modules:
theorem target_theorem : target_conjecture :=
  W10GrussBox8x10Dag.ReductionGate.reduction_gate_ok
    W10GrussBox8x10Dag.BoxZeroToUpperVarianceQuarterWitness.box_var_quarter_ok
    W10GrussBox8x10Dag.WeightedCenteredCovarianceIdentityAdapter.centered_cov_id_ok
    W10GrussBox8x10Dag.WeightedCauchySchwarzCovarianceBoundWitness.weighted_cs_cov_ok

#print axioms target_theorem

end SharpBounds
