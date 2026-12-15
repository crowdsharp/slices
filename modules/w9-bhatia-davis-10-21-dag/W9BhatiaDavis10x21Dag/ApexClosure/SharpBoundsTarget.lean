/- CrowdSharp Constructive Sub-DAG Sink Module: `W9BhatiaDavis10x21Dag.ApexClosure`
   Role: Top-level .olean assembly sink importing W9BhatiaDavis10x21Dag building blocks to close summit-w9-bhatia-davis-variance-envelope-10-21
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import W9BhatiaDavis10x21Dag.Specs
import W9BhatiaDavis10x21Dag.AsymmetricIntervalSecantQuadraticWitness
import W9BhatiaDavis10x21Dag.WeightedSecantMomentAggregationAdapter
import W9BhatiaDavis10x21Dag.ZeroMeanUnitMassLinearCollapseAdapter
import W9BhatiaDavis10x21Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (w x : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i ∧ (-(10 : ℝ)) ≤ x i ∧ x i ≤ (21 : ℝ)) →
    (∑ i : Fin n, w i) = 1 →
    (∑ i : Fin n, w i * x i) = 0 →
    (∑ i : Fin n, w i * (x i) ^ 2) ≤ (210 : ℝ)

-- Prove `theorem target_theorem : target_conjecture := ...` by combining the verified upstream `W9BhatiaDavis10x21Dag.*` modules:
theorem target_theorem : target_conjecture :=
  W9BhatiaDavis10x21Dag.ReductionGate.reduction_gate_ok
    W9BhatiaDavis10x21Dag.AsymmetricIntervalSecantQuadraticWitness.asym_secant_quad_ok
    W9BhatiaDavis10x21Dag.WeightedSecantMomentAggregationAdapter.weighted_moment_agg_ok
    W9BhatiaDavis10x21Dag.ZeroMeanUnitMassLinearCollapseAdapter.zero_mean_collapse_ok

#print axioms target_theorem

end SharpBounds
