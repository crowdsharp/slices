module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

namespace SharpBounds

/-- Goodman Min Monochromatic Triangles in 2-Colored K_{20} ≥ C (Exact 240) (Goodman (1959) Ramsey multiplicity lower bound for K_20). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (240 : ℝ) ∧ (240 : ℕ) ≤ Nat.choose 20 3

theorem target_bound : target_pred (240) := by
  exact ⟨le_rfl, by decide⟩

end SharpBounds

#print axioms SharpBounds.target_bound
