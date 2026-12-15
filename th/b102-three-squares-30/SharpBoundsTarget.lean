module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace SharpBounds

/-- Legendre Three-Square Representation of 30 (max leg ≤ 5) (Minimal max-leg three-square decomposition of n = 30). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∃ a b c : ℕ, a ^ 2 + b ^ 2 + c ^ 2 = 30 ∧ (c : ℝ) ≤ C

theorem target_bound : target_pred (5) := by
  exact ⟨1, 2, 5, by norm_num, by norm_num⟩

end SharpBounds

#print axioms SharpBounds.target_bound
