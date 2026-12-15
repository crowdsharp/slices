/- CrowdSharp Constructive Sub-DAG Sink Module: `W10DpChi2Ratio6Dag.ApexClosure`
   Role: Top-level .olean assembly sink importing W10DpChi2Ratio6Dag building blocks to close summit-w10-differential-privacy-chi2-ceiling-ratio-6
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import W10DpChi2Ratio6Dag.Specs
import W10DpChi2Ratio6Dag.PointwiseLikelihoodProductQuadraticWitness
import W10DpChi2Ratio6Dag.PointwiseChiSquareTermLinearUpperWitness
import W10DpChi2Ratio6Dag.UnitMassChiSquareAggregationAdapter
import W10DpChi2Ratio6Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (p q : Fin n → ℝ),
    (∀ i : Fin n, 0 < p i ∧ 0 < q i ∧ p i ≤ (6 : ℝ) * q i ∧ q i ≤ (6 : ℝ) * p i) →
    (∑ i : Fin n, p i) = 1 →
    (∑ i : Fin n, q i) = 1 →
    (∑ i : Fin n, (p i - q i) ^ 2 / q i) ≤ ((25 : ℝ) / (6 : ℝ))

-- Prove `theorem target_theorem : target_conjecture := ...` by combining the verified upstream `W10DpChi2Ratio6Dag.*` modules:
theorem target_theorem : target_conjecture :=
  W10DpChi2Ratio6Dag.ReductionGate.reduction_gate_ok
    W10DpChi2Ratio6Dag.PointwiseLikelihoodProductQuadraticWitness.likelihood_prod_quad_ok
    W10DpChi2Ratio6Dag.PointwiseChiSquareTermLinearUpperWitness.chi2_term_linear_ok
    W10DpChi2Ratio6Dag.UnitMassChiSquareAggregationAdapter.unit_mass_chi2_agg_ok

#print axioms target_theorem

end SharpBounds
