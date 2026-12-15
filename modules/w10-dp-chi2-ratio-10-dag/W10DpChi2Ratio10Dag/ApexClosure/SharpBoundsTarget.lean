import W10DpChi2Ratio10Dag.Specs
import W10DpChi2Ratio10Dag.PointwiseLikelihoodProductQuadraticWitness
import W10DpChi2Ratio10Dag.PointwiseChiSquareTermLinearUpperWitness
import W10DpChi2Ratio10Dag.UnitMassChiSquareAggregationAdapter
import W10DpChi2Ratio10Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (p q : Fin n → ℝ),
    (∀ i : Fin n, 0 < p i ∧ 0 < q i ∧ p i ≤ (10 : ℝ) * q i ∧ q i ≤ (10 : ℝ) * p i) →
    (∑ i : Fin n, p i) = 1 →
    (∑ i : Fin n, q i) = 1 →
    (∑ i : Fin n, (p i - q i) ^ 2 / q i) ≤ ((81 : ℝ) / (10 : ℝ))

example : target_conjecture = W10DpChi2Ratio10Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W10DpChi2Ratio10Dag.ReductionGate.reduction_gate_ok
    W10DpChi2Ratio10Dag.PointwiseLikelihoodProductQuadraticWitness.likelihood_prod_quad_ok
    W10DpChi2Ratio10Dag.PointwiseChiSquareTermLinearUpperWitness.chi2_term_linear_ok
    W10DpChi2Ratio10Dag.UnitMassChiSquareAggregationAdapter.unit_mass_chi2_agg_ok

end SharpBounds
