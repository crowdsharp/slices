import W12ZModEnergyN11Dag.Specs
import W12ZModEnergyN11Dag.ZeroShiftL2FloorWitness
import W12ZModEnergyN11Dag.OffZeroAutocorrelationCauchySchwarzWitness
import W12ZModEnergyN11Dag.MonotoneQuadraticEnergyFloorAdapter
import W12ZModEnergyN11Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (f : ZMod 11 → ℝ),
    (∀ x : ZMod 11, 0 ≤ f x) →
    (∑ x : ZMod 11, f x) = 1 →
    ((1 : ℝ) / (2 : ℝ)) ≤ f 0 →
    ((2051 : ℝ) / (16000 : ℝ)) ≤ (∑ d : ZMod 11, (∑ x : ZMod 11, f x * f (x - d)) ^ 2)

theorem target_theorem : target_conjecture :=
  W12ZModEnergyN11Dag.ReductionGate.reduction_gate_ok
    W12ZModEnergyN11Dag.ZeroShiftL2FloorWitness.zmod_zero_l2_ok
    W12ZModEnergyN11Dag.OffZeroAutocorrelationCauchySchwarzWitness.zmod_offzero_cs_ok
    W12ZModEnergyN11Dag.MonotoneQuadraticEnergyFloorAdapter.zmod_quad_mono_ok

end SharpBounds
