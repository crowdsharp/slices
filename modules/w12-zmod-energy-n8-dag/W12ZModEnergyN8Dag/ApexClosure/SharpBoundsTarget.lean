/- CrowdSharp Constructive Sub-DAG Sink Module: `W12ZModEnergyN8Dag.ApexClosure`
   Role: Top-level .olean assembly sink importing W12ZModEnergyN8Dag building blocks to close summit-w12-zmod-difference-energy-floor-n8
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import W12ZModEnergyN8Dag.Specs
import W12ZModEnergyN8Dag.ZeroShiftL2FloorWitness
import W12ZModEnergyN8Dag.OffZeroAutocorrelationCauchySchwarzWitness
import W12ZModEnergyN8Dag.MonotoneQuadraticEnergyFloorAdapter
import W12ZModEnergyN8Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (f : ZMod 8 → ℝ),
    (∀ x : ZMod 8, 0 ≤ f x) →
    (∑ x : ZMod 8, f x) = 1 →
    ((1 : ℝ) / (2 : ℝ)) ≤ f 0 →
    ((53 : ℝ) / (343 : ℝ)) ≤ (∑ d : ZMod 8, (∑ x : ZMod 8, f x * f (x - d)) ^ 2)

example : target_conjecture = W12ZModEnergyN8Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W12ZModEnergyN8Dag.ReductionGate.reduction_gate_ok
    W12ZModEnergyN8Dag.ZeroShiftL2FloorWitness.zmod_zero_l2_ok
    W12ZModEnergyN8Dag.OffZeroAutocorrelationCauchySchwarzWitness.zmod_offzero_cs_ok
    W12ZModEnergyN8Dag.MonotoneQuadraticEnergyFloorAdapter.zmod_quad_mono_ok

end SharpBounds

#print axioms SharpBounds.target_theorem
