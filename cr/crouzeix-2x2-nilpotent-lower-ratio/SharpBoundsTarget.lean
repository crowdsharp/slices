import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Crouzeix Exact 2×2 Numerical-Range Operator Norm Ratio (‖p(A)‖₂ / sup_{W(A)} |p| = 2) (`crouzeix-2x2-nilpotent-lower-ratio`):
    Exact extremal ratio between operator spectral norm and numerical-range supremum norm on 2×2 matrices. -/
def target_prop (C : ℝ) : Prop :=
  ∃ a : ℝ, (∀ u1 u2 : ℝ, u1 ^ 2 + u2 ^ 2 = 1 → |a * u1 * u2| ≤ 1) ∧ C ≤ |a|

end SharpBounds

namespace SharpBounds
theorem target_bound : target_prop (2) := by
  refine ⟨2, ?_, by norm_num⟩
  intro u1 u2 h
  rw [abs_le]
  constructor
  · nlinarith only [sq_nonneg (u1 + u2), h]
  · nlinarith only [sq_nonneg (u1 - u2), h]
end SharpBounds

#print axioms SharpBounds.target_bound
