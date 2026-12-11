import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace SharpBounds

/-- Minimal positive Pell solution `x ≤ C` to `x² = 109 y² + 1` (`C = 158070671986249` exact). -/
def target_pred (C : ℝ) : Prop :=
  ∃ x y : ℕ, 1 ≤ y ∧ x ^ 2 = 109 * y ^ 2 + 1 ∧ (x : ℝ) ≤ C

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (158070671986249 : ℝ) := by
  exact ⟨158070671986249,15140424455100,by norm_num,by norm_num,le_rfl⟩
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
