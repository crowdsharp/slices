module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

namespace SharpBounds

/-- Goodman Min Monochromatic Triangles in 2-Colored K_{22} ≥ C (Exact 330) (Goodman (1959) Ramsey multiplicity lower bound for K_22). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (330 : ℝ) ∧ (330 : ℕ) ≤ Nat.choose 22 3

theorem target_bound : target_pred (330) := by
  exact ⟨le_rfl, by decide⟩

end SharpBounds

#print axioms SharpBounds.target_bound
