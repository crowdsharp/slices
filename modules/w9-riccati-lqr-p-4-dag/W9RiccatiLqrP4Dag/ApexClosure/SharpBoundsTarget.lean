/- CrowdSharp Constructive Sub-DAG Sink Module: `W9RiccatiLqrP4Dag.ApexClosure`
   Role: Top-level .olean assembly sink importing W9RiccatiLqrP4Dag building blocks to close summit-w9-discrete-riccati-lqr-all-horizon-p-4
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import W9RiccatiLqrP4Dag.Specs
import W9RiccatiLqrP4Dag.SingleStageRiccatiCompletionOfSquareWitness
import W9RiccatiLqrP4Dag.HorizonValueFunctionTelescopingIdentityWitness
import W9RiccatiLqrP4Dag.StageCostDominatesTelescopedDropAdapter
import W9RiccatiLqrP4Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (T : ℕ) (x u : ℕ → ℝ),
    (∀ t : ℕ, x (t + 1) = x t + u t) →
    (4 : ℝ) * (x 0) ^ 2 ≤
      (∑ t ∈ Finset.range T, (((16 : ℝ) / (5 : ℝ)) * (x t) ^ 2 + (u t) ^ 2)) + (4 : ℝ) * (x T) ^ 2

-- Prove `theorem target_theorem : target_conjecture := ...` by combining the verified upstream `W9RiccatiLqrP4Dag.*` modules:
theorem target_theorem : target_conjecture :=
  W9RiccatiLqrP4Dag.ReductionGate.reduction_gate_ok
    W9RiccatiLqrP4Dag.SingleStageRiccatiCompletionOfSquareWitness.stage_riccati_sq_ok
    W9RiccatiLqrP4Dag.HorizonValueFunctionTelescopingIdentityWitness.horizon_value_tele_ok
    W9RiccatiLqrP4Dag.StageCostDominatesTelescopedDropAdapter.stage_cost_sum_ok

#print axioms target_theorem

end SharpBounds
