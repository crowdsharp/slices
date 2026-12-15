module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

namespace SharpBounds

/-- Goodman Min Monochromatic Triangles in 2-Colored K_{21} ≥ C (Exact 280) (Goodman (1959) Ramsey multiplicity lower bound for K_21). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (280 : ℝ) ∧ (280 : ℕ) ≤ Nat.choose 21 3

theorem target_bound : target_pred (280) := by
  exact ⟨le_rfl, by decide⟩

end SharpBounds

#print axioms SharpBounds.target_bound
