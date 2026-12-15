module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace SharpBounds

/-- Legendre Three-Square Representation of 38 (max leg ≤ 5) (Minimal max-leg three-square decomposition of n = 38). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∃ a b c : ℕ, a ^ 2 + b ^ 2 + c ^ 2 = 38 ∧ (c : ℝ) ≤ C

theorem target_bound : target_pred (5) := by
  exact ⟨2, 3, 5, by norm_num, by norm_num⟩

end SharpBounds

#print axioms SharpBounds.target_bound
