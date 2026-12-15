/- CrowdSharp Constructive Sub-DAG Sink Module: `AzumaHoeffdingMgfDag.ApexClosure`
   Role: Top-level .olean assembly sink importing AzumaHoeffdingMgfDag building blocks to close summit-azuma-hoeffding-martingale-tail
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import AzumaHoeffdingMgfDag.Specs
import AzumaHoeffdingMgfDag.ZeroBoundAzumaMgfEliminator
import AzumaHoeffdingMgfDag.ExpSecantChordBoundedIntervalWitness
import AzumaHoeffdingMgfDag.HyperbolicCoshLeExpHalfSqWitness
import AzumaHoeffdingMgfDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (m : ℕ) (p x : Fin m → ℝ) (c s : ℝ),
    0 ≤ c →
    (∀ i : Fin m, 0 ≤ p i ∧ |x i| ≤ c) →
    (∑ i : Fin m, p i = 1) →
    (∑ i : Fin m, p i * x i = 0) →
    (∑ i : Fin m, p i * Real.exp (s * x i)) ≤ Real.exp (((s ^ 2) * (c ^ 2)) / 2)

theorem target_theorem : target_conjecture :=
  AzumaHoeffdingMgfDag.ReductionGate.reduction_gate_ok
    AzumaHoeffdingMgfDag.ZeroBoundAzumaMgfEliminator.zero_bound_azuma_ok
    AzumaHoeffdingMgfDag.ExpSecantChordBoundedIntervalWitness.exp_secant_chord_ok
    AzumaHoeffdingMgfDag.HyperbolicCoshLeExpHalfSqWitness.cosh_le_exp_half_sq_ok

#print axioms target_theorem

end SharpBounds
