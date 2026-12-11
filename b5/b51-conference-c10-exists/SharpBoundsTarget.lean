import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Symmetric Conference Matrix of order `10`:
    `C i i = 0`, `C i j ∈ {-1, 1}` for `i ≠ j`, `C i j = C j i`, and orthogonal rows (`C ≤ 10`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ (10 : ℝ) ∧
  ∃ M : Fin 10 → Fin 10 → ℤ,
    (∀ i : Fin 10, M i i = 0) ∧
    (∀ i j : Fin 10, M i j = M j i) ∧
    (∀ i j : Fin 10, i ≠ j → M i j = 1 ∨ M i j = -1) ∧
    (∀ i j : Fin 10, i ≠ j → (∑ k : Fin 10, M i k * M j k) = 0)

end SharpBounds

namespace SharpBounds
private def H : Fin 10 → Fin 10 → ℤ := ![![0, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![1, 0, 1, 1, 1, -1, -1, 1, -1, -1], ![1, 1, 0, 1, -1, 1, -1, -1, 1, -1], ![1, 1, 1, 0, -1, -1, 1, -1, -1, 1], ![1, 1, -1, -1, 0, 1, 1, 1, -1, -1], ![1, -1, 1, -1, 1, 0, 1, -1, 1, -1], ![1, -1, -1, 1, 1, 1, 0, -1, -1, 1], ![1, 1, -1, -1, 1, -1, -1, 0, 1, 1], ![1, -1, 1, -1, -1, 1, -1, 1, 0, 1], ![1, -1, -1, 1, -1, -1, 1, 1, 1, 0]]

theorem target_bound : target_pred (10) := by
  refine ⟨by norm_num,H,by decide,by decide,by decide,?_⟩
  decide
end SharpBounds

#print axioms SharpBounds.target_bound
