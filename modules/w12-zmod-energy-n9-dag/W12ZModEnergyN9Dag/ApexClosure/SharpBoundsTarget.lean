/- CrowdSharp Constructive Sub-DAG Sink Module: `W12ZModEnergyN9Dag.ApexClosure`
   Role: Top-level .olean assembly sink importing W12ZModEnergyN9Dag building blocks to close summit-w12-zmod-difference-energy-floor-n9
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import W12ZModEnergyN9Dag.Specs
import W12ZModEnergyN9Dag.ZeroShiftL2FloorWitness
import W12ZModEnergyN9Dag.OffZeroAutocorrelationCauchySchwarzWitness
import W12ZModEnergyN9Dag.MonotoneQuadraticEnergyFloorAdapter
import W12ZModEnergyN9Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (f : ZMod 9 → ℝ),
    (∀ x : ZMod 9, 0 ≤ f x) →
    (∑ x : ZMod 9, f x) = 1 →
    ((1 : ℝ) / (2 : ℝ)) ≤ f 0 →
    ((1177 : ℝ) / (8192 : ℝ)) ≤ (∑ d : ZMod 9, (∑ x : ZMod 9, f x * f (x - d)) ^ 2)

example : target_conjecture = W12ZModEnergyN9Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W12ZModEnergyN9Dag.ReductionGate.reduction_gate_ok
    W12ZModEnergyN9Dag.ZeroShiftL2FloorWitness.zmod_zero_l2_ok
    W12ZModEnergyN9Dag.OffZeroAutocorrelationCauchySchwarzWitness.zmod_offzero_cs_ok
    W12ZModEnergyN9Dag.MonotoneQuadraticEnergyFloorAdapter.zmod_quad_mono_ok

end SharpBounds

#print axioms SharpBounds.target_theorem
