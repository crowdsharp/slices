import Mathlib.Basic.Real.Basic

open scoped Classical

namespace SharpBounds

/-- Open Conjecture Frontier Constant — Tate Conjecture First Open Codimension for General Smooth Projective Varieties (r = C, Exact C = 1) (`w8-tate-conjecture-codim-1`):
    Unlike the Hodge conjecture (where Lefschetz (1,1) solves r = 1), the Tate conjecture is already open at divisor codimension C = 1. -/
def target_pred (C : ℝ) : Prop := (1 : ℝ) ≤ C ∧ C ≤ 1

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1 : ℝ) := by
  exact ⟨le_rfl, le_rfl⟩
end SharpBounds

#print axioms SharpBounds.target_bound
