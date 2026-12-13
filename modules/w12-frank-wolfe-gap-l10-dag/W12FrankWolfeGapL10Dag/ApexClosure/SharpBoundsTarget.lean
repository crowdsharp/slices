/- CrowdSharp Constructive Sub-DAG Sink Module: `W12FrankWolfeGapL10Dag.ApexClosure`
   Role: Top-level .olean assembly sink importing W12FrankWolfeGapL10Dag building blocks to close summit-w12-frank-wolfe-all-horizon-primal-gap-l10
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import W12FrankWolfeGapL10Dag.Specs
import W12FrankWolfeGapL10Dag.BaseHorizonInitialBoundWitness
import W12FrankWolfeGapL10Dag.SingleStepScaledGapIncrementAdapter
import W12FrankWolfeGapL10Dag.AllHorizonInductiveTelescopingAdapter
import W12FrankWolfeGapL10Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (K : ℕ) (h : ℕ → ℝ),
    0 ≤ h 0 → h 0 ≤ (1 : ℝ) →
    (∀ j : ℕ, j < K → (((j + 2 : ℕ) : ℝ) * ((j + 3 : ℕ) : ℝ)) * h (j + 1) ≤
      (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ)) * h j + (20 : ℝ)) →
    (((K + 1 : ℕ) : ℝ) * ((K + 2 : ℕ) : ℝ)) * h K ≤ (2 : ℝ) + (20 : ℝ) * (K : ℝ)

example : target_conjecture = W12FrankWolfeGapL10Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W12FrankWolfeGapL10Dag.ReductionGate.reduction_gate_ok
    W12FrankWolfeGapL10Dag.BaseHorizonInitialBoundWitness.fw_base_horizon_ok
    W12FrankWolfeGapL10Dag.SingleStepScaledGapIncrementAdapter.fw_step_inc_ok
    W12FrankWolfeGapL10Dag.AllHorizonInductiveTelescopingAdapter.fw_induct_telescope_ok

end SharpBounds

#print axioms SharpBounds.target_theorem
