import W12ZModEnergyN10Dag.Specs
import W12ZModEnergyN10Dag.ZeroShiftL2FloorWitness
import W12ZModEnergyN10Dag.OffZeroAutocorrelationCauchySchwarzWitness
import W12ZModEnergyN10Dag.MonotoneQuadraticEnergyFloorAdapter
import W12ZModEnergyN10Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (f : ZMod 10 → ℝ),
    (∀ x : ZMod 10, 0 ≤ f x) →
    (∑ x : ZMod 10, f x) = 1 →
    ((1 : ℝ) / (2 : ℝ)) ≤ f 0 →
    ((197 : ℝ) / (1458 : ℝ)) ≤ (∑ d : ZMod 10, (∑ x : ZMod 10, f x * f (x - d)) ^ 2)

theorem target_theorem : target_conjecture :=
  W12ZModEnergyN10Dag.ReductionGate.reduction_gate_ok
    W12ZModEnergyN10Dag.ZeroShiftL2FloorWitness.zmod_zero_l2_ok
    W12ZModEnergyN10Dag.OffZeroAutocorrelationCauchySchwarzWitness.zmod_offzero_cs_ok
    W12ZModEnergyN10Dag.MonotoneQuadraticEnergyFloorAdapter.zmod_quad_mono_ok

end SharpBounds
