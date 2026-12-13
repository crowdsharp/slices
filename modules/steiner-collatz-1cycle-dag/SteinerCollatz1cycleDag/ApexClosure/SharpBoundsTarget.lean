import SteinerCollatz1cycleDag.Specs
import SteinerCollatz1cycleDag.SingleShiftM1ForcesK1Eliminator
import SteinerCollatz1cycleDag.DivisibilityNarrowBandSqueezeAdapter
import SteinerCollatz1cycleDag.BakerSteinerTwoPlusNo1CycleWitness
import SteinerCollatz1cycleDag.ReductionGate

open scoped Classical

namespace SharpBounds.Summits

def target_conjecture : Prop :=
  ∀ (k m : ℕ), 1 ≤ k → 1 ≤ m → (2 : ℕ) ^ (k + m) > (3 : ℕ) ^ k →
    ((2 : ℕ) ^ (k + m) - (3 : ℕ) ^ k) ∣ ((3 : ℕ) ^ k - (2 : ℕ) ^ k) → k = 1 ∧ m = 1

example : target_conjecture = SteinerCollatz1cycleDag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  SteinerCollatz1cycleDag.ReductionGate.reduction_gate_ok
    SteinerCollatz1cycleDag.SingleShiftM1ForcesK1Eliminator.single_shift_m1_k1_ok
    SteinerCollatz1cycleDag.DivisibilityNarrowBandSqueezeAdapter.div_narrow_band_collatz_ok
    SteinerCollatz1cycleDag.BakerSteinerTwoPlusNo1CycleWitness.baker_steiner_no_1cycle_ok

end SharpBounds.Summits
