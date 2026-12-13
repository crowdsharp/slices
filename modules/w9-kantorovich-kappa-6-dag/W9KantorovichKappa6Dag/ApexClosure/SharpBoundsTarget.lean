/- CrowdSharp Constructive Sub-DAG Sink Module: `W9KantorovichKappa6Dag.ApexClosure`
   Role: Top-level .olean assembly sink importing W9KantorovichKappa6Dag building blocks to close summit-w9-kantorovich-reverse-cauchy-kappa-6
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import W9KantorovichKappa6Dag.Specs
import W9KantorovichKappa6Dag.PointwiseSecantHyperbolaUpperWitness
import W9KantorovichKappa6Dag.WeightedLinearSecantAggregationAdapter
import W9KantorovichKappa6Dag.ScaledAmGmProductFromSumUpperWitness
import W9KantorovichKappa6Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (w x : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i ∧ (1 : ℝ) ≤ x i ∧ x i ≤ (6 : ℝ)) →
    (∑ i : Fin n, w i * x i) * (∑ i : Fin n, w i / x i) ≤ ((49 : ℝ) / (24 : ℝ)) * (∑ i : Fin n, w i) ^ 2

-- Prove `theorem target_theorem : target_conjecture := ...` by combining the verified upstream `W9KantorovichKappa6Dag.*` modules:
theorem target_theorem : target_conjecture :=
  W9KantorovichKappa6Dag.ReductionGate.reduction_gate_ok
    W9KantorovichKappa6Dag.PointwiseSecantHyperbolaUpperWitness.secant_hyp_upper_ok
    W9KantorovichKappa6Dag.WeightedLinearSecantAggregationAdapter.weighted_secant_sum_ok
    W9KantorovichKappa6Dag.ScaledAmGmProductFromSumUpperWitness.scaled_amgm_prod_ok

#print axioms target_theorem

end SharpBounds
