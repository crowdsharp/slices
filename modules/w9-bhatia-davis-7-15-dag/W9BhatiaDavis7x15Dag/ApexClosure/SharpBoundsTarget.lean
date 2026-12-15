import W9BhatiaDavis7x15Dag.Specs
import W9BhatiaDavis7x15Dag.AsymmetricIntervalSecantQuadraticWitness
import W9BhatiaDavis7x15Dag.WeightedSecantMomentAggregationAdapter
import W9BhatiaDavis7x15Dag.ZeroMeanUnitMassLinearCollapseAdapter
import W9BhatiaDavis7x15Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (w x : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i ∧ (-(7 : ℝ)) ≤ x i ∧ x i ≤ (15 : ℝ)) →
    (∑ i : Fin n, w i) = 1 →
    (∑ i : Fin n, w i * x i) = 0 →
    (∑ i : Fin n, w i * (x i) ^ 2) ≤ (105 : ℝ)

example : target_conjecture = W9BhatiaDavis7x15Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W9BhatiaDavis7x15Dag.ReductionGate.reduction_gate_ok
    W9BhatiaDavis7x15Dag.AsymmetricIntervalSecantQuadraticWitness.asym_secant_quad_ok
    W9BhatiaDavis7x15Dag.WeightedSecantMomentAggregationAdapter.weighted_moment_agg_ok
    W9BhatiaDavis7x15Dag.ZeroMeanUnitMassLinearCollapseAdapter.zero_mean_collapse_ok

end SharpBounds
