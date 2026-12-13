import W11CantelliTailT6Dag.Specs
import W11CantelliTailT6Dag.CantelliShiftedQuadraticTailDominanceWitness
import W11CantelliTailT6Dag.CantelliShiftedSecondMomentCeilingAdapter
import W11CantelliTailT6Dag.CantelliSquareCancellationDivisionAdapter
import W11CantelliTailT6Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (w x : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, w i) = 1 →
    (∑ i : Fin n, w i * x i) = 0 →
    (∑ i : Fin n, w i * (x i) ^ 2) ≤ 1 →
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => (6 : ℝ) ≤ x i), w i) ≤ ((1 : ℝ) / (37 : ℝ))

theorem target_theorem : target_conjecture :=
  W11CantelliTailT6Dag.ReductionGate.reduction_gate_ok
    W11CantelliTailT6Dag.CantelliShiftedQuadraticTailDominanceWitness.cantelli_quad_dom_ok
    W11CantelliTailT6Dag.CantelliShiftedSecondMomentCeilingAdapter.cantelli_moment_ceil_ok
    W11CantelliTailT6Dag.CantelliSquareCancellationDivisionAdapter.cantelli_sq_div_ok

end SharpBounds
