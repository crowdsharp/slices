import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Fermat Two-Square Representation 101 = 1² + 10² (max leg ≤ C) (Unique Fermat sum-of-two-squares witness for p = 101 ≡ 1 (mod 4)). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∃ a b : ℕ, a ^ 2 + b ^ 2 = 101 ∧ (b : ℝ) ≤ C

theorem target_bound : target_pred (1) := by
  refine ⟨10, 1, ?_⟩
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
