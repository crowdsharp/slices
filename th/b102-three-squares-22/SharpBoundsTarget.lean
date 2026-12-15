module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace SharpBounds

/-- Legendre Three-Square Representation of 22 (max leg ≤ 3) (Minimal max-leg three-square decomposition of n = 22). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∃ a b c : ℕ, a ^ 2 + b ^ 2 + c ^ 2 = 22 ∧ (c : ℝ) ≤ C

theorem target_bound : target_pred (3) := by
  exact ⟨2, 3, 3, by norm_num, by norm_num⟩

end SharpBounds

#print axioms SharpBounds.target_bound
