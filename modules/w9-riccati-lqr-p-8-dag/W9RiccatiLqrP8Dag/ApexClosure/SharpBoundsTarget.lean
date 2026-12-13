import W9RiccatiLqrP8Dag.Specs
import W9RiccatiLqrP8Dag.SingleStageRiccatiCompletionOfSquareWitness
import W9RiccatiLqrP8Dag.HorizonValueFunctionTelescopingIdentityWitness
import W9RiccatiLqrP8Dag.StageCostDominatesTelescopedDropAdapter
import W9RiccatiLqrP8Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (T : ℕ) (x u : ℕ → ℝ),
    (∀ t : ℕ, x (t + 1) = x t + u t) →
    (8 : ℝ) * (x 0) ^ 2 ≤
      (∑ t ∈ Finset.range T, (((64 : ℝ) / (9 : ℝ)) * (x t) ^ 2 + (u t) ^ 2)) + (8 : ℝ) * (x T) ^ 2

example : target_conjecture = W9RiccatiLqrP8Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W9RiccatiLqrP8Dag.ReductionGate.reduction_gate_ok
    W9RiccatiLqrP8Dag.SingleStageRiccatiCompletionOfSquareWitness.stage_riccati_sq_ok
    W9RiccatiLqrP8Dag.HorizonValueFunctionTelescopingIdentityWitness.horizon_value_tele_ok
    W9RiccatiLqrP8Dag.StageCostDominatesTelescopedDropAdapter.stage_cost_sum_ok

end SharpBounds
