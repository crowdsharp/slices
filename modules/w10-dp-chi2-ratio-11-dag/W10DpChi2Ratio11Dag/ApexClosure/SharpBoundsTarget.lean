import W10DpChi2Ratio11Dag.Specs
import W10DpChi2Ratio11Dag.PointwiseLikelihoodProductQuadraticWitness
import W10DpChi2Ratio11Dag.PointwiseChiSquareTermLinearUpperWitness
import W10DpChi2Ratio11Dag.UnitMassChiSquareAggregationAdapter
import W10DpChi2Ratio11Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (p q : Fin n → ℝ),
    (∀ i : Fin n, 0 < p i ∧ 0 < q i ∧ p i ≤ (11 : ℝ) * q i ∧ q i ≤ (11 : ℝ) * p i) →
    (∑ i : Fin n, p i) = 1 →
    (∑ i : Fin n, q i) = 1 →
    (∑ i : Fin n, (p i - q i) ^ 2 / q i) ≤ ((100 : ℝ) / (11 : ℝ))

example : target_conjecture = W10DpChi2Ratio11Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W10DpChi2Ratio11Dag.ReductionGate.reduction_gate_ok
    W10DpChi2Ratio11Dag.PointwiseLikelihoodProductQuadraticWitness.likelihood_prod_quad_ok
    W10DpChi2Ratio11Dag.PointwiseChiSquareTermLinearUpperWitness.chi2_term_linear_ok
    W10DpChi2Ratio11Dag.UnitMassChiSquareAggregationAdapter.unit_mass_chi2_agg_ok

end SharpBounds
