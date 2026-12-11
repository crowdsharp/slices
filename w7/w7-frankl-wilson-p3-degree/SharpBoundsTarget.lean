import Mathlib.Basic.Real.Basic

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — Frankl–Wilson Polynomial Degree Ceiling for Prime p = 3 (Exact C = 2) (`w7-frankl-wilson-p3-degree`):
    For p = 3, the modular intersection polynomial has degree p - 1 = 2, bounding |F| ≤ 1 + n + C(n, 2). -/
def target_pred (C : ℝ) : Prop := (2 : ℝ) ≤ C ∧ C ≤ 2

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (2) := ⟨le_rfl,le_rfl⟩
end SharpBounds

#print axioms SharpBounds.target_bound
