/- CrowdSharp Constructive Sub-DAG Sink Module: `W9KantorovichKappa5Dag.ApexClosure`
   Role: Top-level .olean assembly sink importing W9KantorovichKappa5Dag building blocks to close summit-w9-kantorovich-reverse-cauchy-kappa-5
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import W9KantorovichKappa5Dag.Specs
import W9KantorovichKappa5Dag.PointwiseSecantHyperbolaUpperWitness
import W9KantorovichKappa5Dag.WeightedLinearSecantAggregationAdapter
import W9KantorovichKappa5Dag.ScaledAmGmProductFromSumUpperWitness
import W9KantorovichKappa5Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (w x : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i ∧ (1 : ℝ) ≤ x i ∧ x i ≤ (5 : ℝ)) →
    (∑ i : Fin n, w i * x i) * (∑ i : Fin n, w i / x i) ≤ ((9 : ℝ) / (5 : ℝ)) * (∑ i : Fin n, w i) ^ 2

-- Prove `theorem target_theorem : target_conjecture := ...` by combining the verified upstream `W9KantorovichKappa5Dag.*` modules:
theorem target_theorem : target_conjecture :=
  W9KantorovichKappa5Dag.ReductionGate.reduction_gate_ok
    W9KantorovichKappa5Dag.PointwiseSecantHyperbolaUpperWitness.secant_hyp_upper_ok
    W9KantorovichKappa5Dag.WeightedLinearSecantAggregationAdapter.weighted_secant_sum_ok
    W9KantorovichKappa5Dag.ScaledAmGmProductFromSumUpperWitness.scaled_amgm_prod_ok

#print axioms target_theorem

end SharpBounds
