import W12ZModEnergyN3Dag.Specs
import W12ZModEnergyN3Dag.ZeroShiftL2FloorWitness
import W12ZModEnergyN3Dag.OffZeroAutocorrelationCauchySchwarzWitness
import W12ZModEnergyN3Dag.MonotoneQuadraticEnergyFloorAdapter
import W12ZModEnergyN3Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (f : ZMod 3 → ℝ),
    (∀ x : ZMod 3, 0 ≤ f x) →
    (∑ x : ZMod 3, f x) = 1 →
    ((1 : ℝ) / (2 : ℝ)) ≤ f 0 →
    ((43 : ℝ) / (128 : ℝ)) ≤ (∑ d : ZMod 3, (∑ x : ZMod 3, f x * f (x - d)) ^ 2)

theorem target_theorem : target_conjecture :=
  W12ZModEnergyN3Dag.ReductionGate.reduction_gate_ok
    W12ZModEnergyN3Dag.ZeroShiftL2FloorWitness.zmod_zero_l2_ok
    W12ZModEnergyN3Dag.OffZeroAutocorrelationCauchySchwarzWitness.zmod_offzero_cs_ok
    W12ZModEnergyN3Dag.MonotoneQuadraticEnergyFloorAdapter.zmod_quad_mono_ok

end SharpBounds
