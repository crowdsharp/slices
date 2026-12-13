import W12ZModEnergyN5Dag.Specs
import W12ZModEnergyN5Dag.ZeroShiftL2FloorWitness
import W12ZModEnergyN5Dag.OffZeroAutocorrelationCauchySchwarzWitness
import W12ZModEnergyN5Dag.MonotoneQuadraticEnergyFloorAdapter
import W12ZModEnergyN5Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (f : ZMod 5 → ℝ),
    (∀ x : ZMod 5, 0 ≤ f x) →
    (∑ x : ZMod 5, f x) = 1 →
    ((1 : ℝ) / (2 : ℝ)) ≤ f 0 →
    ((221 : ℝ) / (1024 : ℝ)) ≤ (∑ d : ZMod 5, (∑ x : ZMod 5, f x * f (x - d)) ^ 2)

theorem target_theorem : target_conjecture :=
  W12ZModEnergyN5Dag.ReductionGate.reduction_gate_ok
    W12ZModEnergyN5Dag.ZeroShiftL2FloorWitness.zmod_zero_l2_ok
    W12ZModEnergyN5Dag.OffZeroAutocorrelationCauchySchwarzWitness.zmod_offzero_cs_ok
    W12ZModEnergyN5Dag.MonotoneQuadraticEnergyFloorAdapter.zmod_quad_mono_ok

end SharpBounds
