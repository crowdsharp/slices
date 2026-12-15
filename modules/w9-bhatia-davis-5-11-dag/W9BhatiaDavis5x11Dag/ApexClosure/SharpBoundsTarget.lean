import W9BhatiaDavis5x11Dag.Specs
import W9BhatiaDavis5x11Dag.AsymmetricIntervalSecantQuadraticWitness
import W9BhatiaDavis5x11Dag.WeightedSecantMomentAggregationAdapter
import W9BhatiaDavis5x11Dag.ZeroMeanUnitMassLinearCollapseAdapter
import W9BhatiaDavis5x11Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (w x : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i ∧ (-(5 : ℝ)) ≤ x i ∧ x i ≤ (11 : ℝ)) →
    (∑ i : Fin n, w i) = 1 →
    (∑ i : Fin n, w i * x i) = 0 →
    (∑ i : Fin n, w i * (x i) ^ 2) ≤ (55 : ℝ)

example : target_conjecture = W9BhatiaDavis5x11Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W9BhatiaDavis5x11Dag.ReductionGate.reduction_gate_ok
    W9BhatiaDavis5x11Dag.AsymmetricIntervalSecantQuadraticWitness.asym_secant_quad_ok
    W9BhatiaDavis5x11Dag.WeightedSecantMomentAggregationAdapter.weighted_moment_agg_ok
    W9BhatiaDavis5x11Dag.ZeroMeanUnitMassLinearCollapseAdapter.zero_mean_collapse_ok

end SharpBounds
