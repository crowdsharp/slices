import W9RiccatiLqrP3Dag.Specs
import W9RiccatiLqrP3Dag.SingleStageRiccatiCompletionOfSquareWitness
import W9RiccatiLqrP3Dag.HorizonValueFunctionTelescopingIdentityWitness
import W9RiccatiLqrP3Dag.StageCostDominatesTelescopedDropAdapter
import W9RiccatiLqrP3Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (T : ℕ) (x u : ℕ → ℝ),
    (∀ t : ℕ, x (t + 1) = x t + u t) →
    (3 : ℝ) * (x 0) ^ 2 ≤
      (∑ t ∈ Finset.range T, (((9 : ℝ) / (4 : ℝ)) * (x t) ^ 2 + (u t) ^ 2)) + (3 : ℝ) * (x T) ^ 2

example : target_conjecture = W9RiccatiLqrP3Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W9RiccatiLqrP3Dag.ReductionGate.reduction_gate_ok
    W9RiccatiLqrP3Dag.SingleStageRiccatiCompletionOfSquareWitness.stage_riccati_sq_ok
    W9RiccatiLqrP3Dag.HorizonValueFunctionTelescopingIdentityWitness.horizon_value_tele_ok
    W9RiccatiLqrP3Dag.StageCostDominatesTelescopedDropAdapter.stage_cost_sum_ok

end SharpBounds
