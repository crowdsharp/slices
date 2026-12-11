import Mathlib.Basic.Real.Basic

open scoped Classical

namespace SharpBounds

/-- Open Conjecture Frontier Constant — Conjectured Negative K-Theory Vanishing Threshold for Z[G] (K_{-i}(Z[G]) = 0 for i ≥ C, Target C = 2) (`w7-farrell-jones-neg-k-vanishing`):
    Farrell–Jones implies K_{-i}(Z[G]) = 0 for all i ≥ 2 (while K_{-1}(Z[G]) can be nonzero for finite groups). -/
def target_pred (C : ℝ) : Prop := (2 : ℝ) ≤ C ∧ C ≤ 2

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (2 : ℝ) := by
  exact ⟨le_rfl, le_rfl⟩
end SharpBounds

#print axioms SharpBounds.target_bound
