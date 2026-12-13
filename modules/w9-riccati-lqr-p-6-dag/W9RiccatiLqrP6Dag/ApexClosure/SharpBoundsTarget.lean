import W9RiccatiLqrP6Dag.Specs
import W9RiccatiLqrP6Dag.SingleStageRiccatiCompletionOfSquareWitness
import W9RiccatiLqrP6Dag.HorizonValueFunctionTelescopingIdentityWitness
import W9RiccatiLqrP6Dag.StageCostDominatesTelescopedDropAdapter
import W9RiccatiLqrP6Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (T : ℕ) (x u : ℕ → ℝ),
    (∀ t : ℕ, x (t + 1) = x t + u t) →
    (6 : ℝ) * (x 0) ^ 2 ≤
      (∑ t ∈ Finset.range T, (((36 : ℝ) / (7 : ℝ)) * (x t) ^ 2 + (u t) ^ 2)) + (6 : ℝ) * (x T) ^ 2

example : target_conjecture = W9RiccatiLqrP6Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W9RiccatiLqrP6Dag.ReductionGate.reduction_gate_ok
    W9RiccatiLqrP6Dag.SingleStageRiccatiCompletionOfSquareWitness.stage_riccati_sq_ok
    W9RiccatiLqrP6Dag.HorizonValueFunctionTelescopingIdentityWitness.horizon_value_tele_ok
    W9RiccatiLqrP6Dag.StageCostDominatesTelescopedDropAdapter.stage_cost_sum_ok

end SharpBounds
