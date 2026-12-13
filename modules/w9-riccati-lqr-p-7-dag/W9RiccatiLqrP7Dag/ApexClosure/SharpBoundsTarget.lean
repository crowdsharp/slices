import W9RiccatiLqrP7Dag.Specs
import W9RiccatiLqrP7Dag.SingleStageRiccatiCompletionOfSquareWitness
import W9RiccatiLqrP7Dag.HorizonValueFunctionTelescopingIdentityWitness
import W9RiccatiLqrP7Dag.StageCostDominatesTelescopedDropAdapter
import W9RiccatiLqrP7Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (T : ℕ) (x u : ℕ → ℝ),
    (∀ t : ℕ, x (t + 1) = x t + u t) →
    (7 : ℝ) * (x 0) ^ 2 ≤
      (∑ t ∈ Finset.range T, (((49 : ℝ) / (8 : ℝ)) * (x t) ^ 2 + (u t) ^ 2)) + (7 : ℝ) * (x T) ^ 2

example : target_conjecture = W9RiccatiLqrP7Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W9RiccatiLqrP7Dag.ReductionGate.reduction_gate_ok
    W9RiccatiLqrP7Dag.SingleStageRiccatiCompletionOfSquareWitness.stage_riccati_sq_ok
    W9RiccatiLqrP7Dag.HorizonValueFunctionTelescopingIdentityWitness.horizon_value_tele_ok
    W9RiccatiLqrP7Dag.StageCostDominatesTelescopedDropAdapter.stage_cost_sum_ok

end SharpBounds
