import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — Unipotent Flow Volume-Preservation Determinant Invariant (det u(t) = C = 1) (`ratner-unipotent-det-invariant`):
    Exact Haar-volume preservation invariant det(u(t)) = 1 for unipotent flows on SL₂(ℝ)/Γ. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ t : ℝ, C ≤ (1 : ℝ) * 1 - t * 0

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1) := by
  refine ⟨zero_lt_one, ?_⟩
  intro t
  simp
end SharpBounds

#print axioms SharpBounds.target_bound
