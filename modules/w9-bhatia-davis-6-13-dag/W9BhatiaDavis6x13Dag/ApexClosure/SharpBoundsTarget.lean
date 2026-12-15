import W9BhatiaDavis6x13Dag.Specs
import W9BhatiaDavis6x13Dag.AsymmetricIntervalSecantQuadraticWitness
import W9BhatiaDavis6x13Dag.WeightedSecantMomentAggregationAdapter
import W9BhatiaDavis6x13Dag.ZeroMeanUnitMassLinearCollapseAdapter
import W9BhatiaDavis6x13Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (w x : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i ∧ (-(6 : ℝ)) ≤ x i ∧ x i ≤ (13 : ℝ)) →
    (∑ i : Fin n, w i) = 1 →
    (∑ i : Fin n, w i * x i) = 0 →
    (∑ i : Fin n, w i * (x i) ^ 2) ≤ (78 : ℝ)

example : target_conjecture = W9BhatiaDavis6x13Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W9BhatiaDavis6x13Dag.ReductionGate.reduction_gate_ok
    W9BhatiaDavis6x13Dag.AsymmetricIntervalSecantQuadraticWitness.asym_secant_quad_ok
    W9BhatiaDavis6x13Dag.WeightedSecantMomentAggregationAdapter.weighted_moment_agg_ok
    W9BhatiaDavis6x13Dag.ZeroMeanUnitMassLinearCollapseAdapter.zero_mean_collapse_ok

end SharpBounds
