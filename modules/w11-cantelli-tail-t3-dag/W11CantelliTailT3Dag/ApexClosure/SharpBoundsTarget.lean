import W11CantelliTailT3Dag.Specs
import W11CantelliTailT3Dag.CantelliShiftedQuadraticTailDominanceWitness
import W11CantelliTailT3Dag.CantelliShiftedSecondMomentCeilingAdapter
import W11CantelliTailT3Dag.CantelliSquareCancellationDivisionAdapter
import W11CantelliTailT3Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (w x : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, w i) = 1 →
    (∑ i : Fin n, w i * x i) = 0 →
    (∑ i : Fin n, w i * (x i) ^ 2) ≤ 1 →
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => (3 : ℝ) ≤ x i), w i) ≤ ((1 : ℝ) / (10 : ℝ))

theorem target_theorem : target_conjecture :=
  W11CantelliTailT3Dag.ReductionGate.reduction_gate_ok
    W11CantelliTailT3Dag.CantelliShiftedQuadraticTailDominanceWitness.cantelli_quad_dom_ok
    W11CantelliTailT3Dag.CantelliShiftedSecondMomentCeilingAdapter.cantelli_moment_ceil_ok
    W11CantelliTailT3Dag.CantelliSquareCancellationDivisionAdapter.cantelli_sq_div_ok

end SharpBounds
