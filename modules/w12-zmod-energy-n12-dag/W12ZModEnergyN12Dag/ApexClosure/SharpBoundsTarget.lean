import W12ZModEnergyN12Dag.Specs
import W12ZModEnergyN12Dag.ZeroShiftL2FloorWitness
import W12ZModEnergyN12Dag.OffZeroAutocorrelationCauchySchwarzWitness
import W12ZModEnergyN12Dag.MonotoneQuadraticEnergyFloorAdapter
import W12ZModEnergyN12Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (f : ZMod 12 → ℝ),
    (∀ x : ZMod 12, 0 ≤ f x) →
    (∑ x : ZMod 12, f x) = 1 →
    ((1 : ℝ) / (2 : ℝ)) ≤ f 0 →
    ((163 : ℝ) / (1331 : ℝ)) ≤ (∑ d : ZMod 12, (∑ x : ZMod 12, f x * f (x - d)) ^ 2)

theorem target_theorem : target_conjecture :=
  W12ZModEnergyN12Dag.ReductionGate.reduction_gate_ok
    W12ZModEnergyN12Dag.ZeroShiftL2FloorWitness.zmod_zero_l2_ok
    W12ZModEnergyN12Dag.OffZeroAutocorrelationCauchySchwarzWitness.zmod_offzero_cs_ok
    W12ZModEnergyN12Dag.MonotoneQuadraticEnergyFloorAdapter.zmod_quad_mono_ok

end SharpBounds
