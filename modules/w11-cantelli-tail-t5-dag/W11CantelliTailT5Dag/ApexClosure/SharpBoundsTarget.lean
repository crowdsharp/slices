/- CrowdSharp Constructive Sub-DAG Sink Module: `W11CantelliTailT5Dag.ApexClosure`
   Role: Top-level .olean assembly sink importing W11CantelliTailT5Dag building blocks to close summit-w11-cantelli-onesided-chebyshev-tail-t5
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import W11CantelliTailT5Dag.Specs
import W11CantelliTailT5Dag.CantelliShiftedQuadraticTailDominanceWitness
import W11CantelliTailT5Dag.CantelliShiftedSecondMomentCeilingAdapter
import W11CantelliTailT5Dag.CantelliSquareCancellationDivisionAdapter
import W11CantelliTailT5Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (w x : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, w i) = 1 →
    (∑ i : Fin n, w i * x i) = 0 →
    (∑ i : Fin n, w i * (x i) ^ 2) ≤ 1 →
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => (5 : ℝ) ≤ x i), w i) ≤ ((1 : ℝ) / (26 : ℝ))

example : target_conjecture = W11CantelliTailT5Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W11CantelliTailT5Dag.ReductionGate.reduction_gate_ok
    W11CantelliTailT5Dag.CantelliShiftedQuadraticTailDominanceWitness.cantelli_quad_dom_ok
    W11CantelliTailT5Dag.CantelliShiftedSecondMomentCeilingAdapter.cantelli_moment_ceil_ok
    W11CantelliTailT5Dag.CantelliSquareCancellationDivisionAdapter.cantelli_sq_div_ok

end SharpBounds

#print axioms SharpBounds.target_theorem
