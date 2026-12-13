/- CrowdSharp Constructive Sub-DAG Sink Module: `W12ZModEnergyN7Dag.ApexClosure`
   Role: Top-level .olean assembly sink importing W12ZModEnergyN7Dag building blocks to close summit-w12-zmod-difference-energy-floor-n7
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import W12ZModEnergyN7Dag.Specs
import W12ZModEnergyN7Dag.ZeroShiftL2FloorWitness
import W12ZModEnergyN7Dag.OffZeroAutocorrelationCauchySchwarzWitness
import W12ZModEnergyN7Dag.MonotoneQuadraticEnergyFloorAdapter
import W12ZModEnergyN7Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (f : ZMod 7 → ℝ),
    (∀ x : ZMod 7, 0 ≤ f x) →
    (∑ x : ZMod 7, f x) = 1 →
    ((1 : ℝ) / (2 : ℝ)) ≤ f 0 →
    ((583 : ℝ) / (3456 : ℝ)) ≤ (∑ d : ZMod 7, (∑ x : ZMod 7, f x * f (x - d)) ^ 2)

example : target_conjecture = W12ZModEnergyN7Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W12ZModEnergyN7Dag.ReductionGate.reduction_gate_ok
    W12ZModEnergyN7Dag.ZeroShiftL2FloorWitness.zmod_zero_l2_ok
    W12ZModEnergyN7Dag.OffZeroAutocorrelationCauchySchwarzWitness.zmod_offzero_cs_ok
    W12ZModEnergyN7Dag.MonotoneQuadraticEnergyFloorAdapter.zmod_quad_mono_ok

end SharpBounds

#print axioms SharpBounds.target_theorem
