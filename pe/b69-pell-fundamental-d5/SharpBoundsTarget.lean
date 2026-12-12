import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Fundamental Pell solution for `D = 5`: `∃ x y ≥ 1, x^2 = 5*y^2 + 1 ∧ x ≤ C` (`C = 9`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ x y : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ x ^ 2 = 5 * y ^ 2 + 1 ∧ (x : ℝ) ≤ C

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (9) := by
  exact ⟨9,4,by norm_num,by norm_num,by norm_num,by norm_num⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
