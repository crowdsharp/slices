import W12FrankWolfeGapL9Dag.Specs
import W12FrankWolfeGapL9Dag.BaseHorizonInitialBoundWitness
import W12FrankWolfeGapL9Dag.SingleStepScaledGapIncrementAdapter
import W12FrankWolfeGapL9Dag.AllHorizonInductiveTelescopingAdapter
import W12FrankWolfeGapL9Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (K : ℕ) (h : ℕ → ℝ),
    0 ≤ h 0 → h 0 ≤ (1 : ℝ) →
    (∀ j : ℕ, j < K → (((j + 2 : ℕ) : ℝ) * ((j + 3 : ℕ) : ℝ)) * h (j + 1) ≤
      (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ)) * h j + (18 : ℝ)) →
    (((K + 1 : ℕ) : ℝ) * ((K + 2 : ℕ) : ℝ)) * h K ≤ (2 : ℝ) + (18 : ℝ) * (K : ℝ)

theorem target_theorem : target_conjecture :=
  W12FrankWolfeGapL9Dag.ReductionGate.reduction_gate_ok
    W12FrankWolfeGapL9Dag.BaseHorizonInitialBoundWitness.fw_base_horizon_ok
    W12FrankWolfeGapL9Dag.SingleStepScaledGapIncrementAdapter.fw_step_inc_ok
    W12FrankWolfeGapL9Dag.AllHorizonInductiveTelescopingAdapter.fw_induct_telescope_ok

end SharpBounds
