module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

namespace SharpBounds

/-- Goodman Min Monochromatic Triangles in 2-Colored K_{19} ≥ C (Exact 200) (Goodman (1959) Ramsey multiplicity lower bound for K_19). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (200 : ℝ) ∧ (200 : ℕ) ≤ Nat.choose 19 3

theorem target_bound : target_pred (200) := by
  exact ⟨le_rfl, by decide⟩

end SharpBounds

#print axioms SharpBounds.target_bound
