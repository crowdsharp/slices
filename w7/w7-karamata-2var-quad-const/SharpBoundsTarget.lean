import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Constant — Exact Quadratic Karamata Majorization Factor (x₁² + x₂² − y₁² − y₂² = C(x₁ − y₁)(y₁ − x₂), C = 2) (`w7-karamata-2var-quad-const`):
    Exact factor C = 2 quantifying quadratic Karamata majorization. -/
def target_pred (C : ℝ) : Prop :=
  C ≤ 2 ∧ ∀ (x1 x2 y1 y2 : ℝ), x1 ≥ y1 → y1 ≥ x2 → x1 + x2 = y1 + y2 →
    C * (x1 - y1) * (y1 - x2) ≤ x1 ^ 2 + x2 ^ 2 - (y1 ^ 2 + y2 ^ 2)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (2 : ℝ) := by
  refine ⟨le_rfl,?_⟩
  intro x1 x2 y1 y2 _ _ h
  have hy : y2 = x1 + x2 - y1 := by linarith only [h]
  rw [hy]
  apply le_of_eq
  ring

end SharpBounds

#print axioms SharpBounds.target_bound
