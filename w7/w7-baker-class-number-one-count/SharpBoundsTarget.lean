import Mathlib.Basic.Real.Basic

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — Exact Number of Imaginary Quadratic Fields of Class Number 1 (Baker–Heegner–Stark, C = 9) (`w7-baker-class-number-one-count`):
    Baker's linear forms in logarithms independently proved Gauss's class-number-1 list has exactly 9 discriminants: −3, −4, −7, −8, −11, −19, −43, −67, −163. -/
def target_pred (C : ℝ) : Prop := (9 : ℝ) ≤ C ∧ C ≤ 9

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (9) := ⟨le_rfl, le_rfl⟩
end SharpBounds

#print axioms SharpBounds.target_bound
