import W11RennieCauchy1x3Dag.Specs
import W11RennieCauchy1x3Dag.PointwiseRennieSecantUpperWitness
import W11RennieCauchy1x3Dag.WeightedRennieLinearSumAdapter
import W11RennieCauchy1x3Dag.UnitWeightCeilingNormalizationAdapter
import W11RennieCauchy1x3Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (w x : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i ∧ (1 : ℝ) ≤ x i ∧ x i ≤ (3 : ℝ)) →
    (∑ i : Fin n, w i) = 1 →
    (∑ i : Fin n, w i * x i) + (3 : ℝ) * (∑ i : Fin n, w i / x i) ≤ (4 : ℝ)

theorem target_theorem : target_conjecture :=
  W11RennieCauchy1x3Dag.ReductionGate.reduction_gate_ok
    W11RennieCauchy1x3Dag.PointwiseRennieSecantUpperWitness.rennie_secant_ok
    W11RennieCauchy1x3Dag.WeightedRennieLinearSumAdapter.weighted_rennie_sum_ok
    W11RennieCauchy1x3Dag.UnitWeightCeilingNormalizationAdapter.unit_weight_norm_ok

end SharpBounds
