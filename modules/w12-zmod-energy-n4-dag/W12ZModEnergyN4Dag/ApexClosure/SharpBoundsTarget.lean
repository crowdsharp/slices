import W12ZModEnergyN4Dag.Specs
import W12ZModEnergyN4Dag.ZeroShiftL2FloorWitness
import W12ZModEnergyN4Dag.OffZeroAutocorrelationCauchySchwarzWitness
import W12ZModEnergyN4Dag.MonotoneQuadraticEnergyFloorAdapter
import W12ZModEnergyN4Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (f : ZMod 4 → ℝ),
    (∀ x : ZMod 4, 0 ≤ f x) →
    (∑ x : ZMod 4, f x) = 1 →
    ((1 : ℝ) / (2 : ℝ)) ≤ f 0 →
    ((7 : ℝ) / (27 : ℝ)) ≤ (∑ d : ZMod 4, (∑ x : ZMod 4, f x * f (x - d)) ^ 2)

theorem target_theorem : target_conjecture :=
  W12ZModEnergyN4Dag.ReductionGate.reduction_gate_ok
    W12ZModEnergyN4Dag.ZeroShiftL2FloorWitness.zmod_zero_l2_ok
    W12ZModEnergyN4Dag.OffZeroAutocorrelationCauchySchwarzWitness.zmod_offzero_cs_ok
    W12ZModEnergyN4Dag.MonotoneQuadraticEnergyFloorAdapter.zmod_quad_mono_ok

end SharpBounds
