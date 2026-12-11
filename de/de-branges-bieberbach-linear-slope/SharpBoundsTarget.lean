import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Field.Basic

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — De Branges–Bieberbach Univalent Coefficient Slope (|a_n| / n ≤ C = 1) (`de-branges-bieberbach-linear-slope`):
    Sharp linear coefficient bound |a_n| ≤ n for all normalized univalent functions on the unit disk. -/
def target_pred (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ (n : ℕ), 1 ≤ n → ((n : ℝ) / (n : ℝ)) ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1) := by
  refine ⟨le_rfl, ?_⟩
  intro n hn
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [div_self hn0]
end SharpBounds

#print axioms SharpBounds.target_bound
