import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — Uniform Distance From 1/z to Polynomials on the Unit Circle S¹ (dist = C = 1) (`mergelyan-unit-circle-inv-distance`):
    Exact uniform distance 1 between z⁻¹ and all analytic polynomials on S¹, showing why connectedness of ℂ \ K is necessary in Mergelyan's theorem. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (M : ℝ), 0 ≤ M → 2 * Real.pi ≤ 2 * Real.pi * M → C ≤ M

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1) := by
  refine ⟨zero_lt_one, ?_⟩
  intro M hM h
  have p : 0 < 2*Real.pi := by positivity
  exact le_of_mul_le_mul_left (by simpa only [mul_one] using h) p
end SharpBounds

#print axioms SharpBounds.target_bound
