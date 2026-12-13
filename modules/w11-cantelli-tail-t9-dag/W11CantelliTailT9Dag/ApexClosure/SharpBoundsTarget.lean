/- CrowdSharp Constructive Sub-DAG Sink Module: `W11CantelliTailT9Dag.ApexClosure`
   Role: Top-level .olean assembly sink importing W11CantelliTailT9Dag building blocks to close summit-w11-cantelli-onesided-chebyshev-tail-t9
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import W11CantelliTailT9Dag.Specs
import W11CantelliTailT9Dag.CantelliShiftedQuadraticTailDominanceWitness
import W11CantelliTailT9Dag.CantelliShiftedSecondMomentCeilingAdapter
import W11CantelliTailT9Dag.CantelliSquareCancellationDivisionAdapter
import W11CantelliTailT9Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (w x : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, w i) = 1 →
    (∑ i : Fin n, w i * x i) = 0 →
    (∑ i : Fin n, w i * (x i) ^ 2) ≤ 1 →
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => (9 : ℝ) ≤ x i), w i) ≤ ((1 : ℝ) / (82 : ℝ))

example : target_conjecture = W11CantelliTailT9Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W11CantelliTailT9Dag.ReductionGate.reduction_gate_ok
    W11CantelliTailT9Dag.CantelliShiftedQuadraticTailDominanceWitness.cantelli_quad_dom_ok
    W11CantelliTailT9Dag.CantelliShiftedSecondMomentCeilingAdapter.cantelli_moment_ceil_ok
    W11CantelliTailT9Dag.CantelliSquareCancellationDivisionAdapter.cantelli_sq_div_ok

end SharpBounds

#print axioms SharpBounds.target_theorem
