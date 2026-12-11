import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Euler characteristic of the icosahedron and dodecahedron (`C = 2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ V E F : ℝ, ((V = 12 ∧ E = 30 ∧ F = 20) ∨ (V = 20 ∧ E = 30 ∧ F = 12)) → C ≤ V - E + F

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (2) := by
  rintro V E F (⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩) <;> norm_num
end SharpBounds

#print axioms SharpBounds.target_bound
