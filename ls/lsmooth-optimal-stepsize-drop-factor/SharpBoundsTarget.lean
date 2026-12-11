import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring.RingNF

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — L-Smooth Optimal Gradient Step Drop Factor (f(x − η g) ≤ f(x) − (C / L) ‖g‖₂²) (`lsmooth-optimal-stepsize-drop-factor`):
    Exact sharp constant C = 1/2 in the L-smooth single-step gradient decrease f(x - (1/L)g) <= f(x) - (C/L)||g||^2. -/
def LsmoothOptimalStepsizeDropFactorBound (C : ℝ) : Prop :=
  ∀ (L g2 : ℝ), 0 < L → 0 ≤ g2 →
    ∃ η : ℝ, 0 < η ∧ (-η * g2 + (L * (η ^ 2) / 2) * g2) ≤ -(C / L) * g2

end SharpBounds

namespace SharpBounds
theorem target_bound : LsmoothOptimalStepsizeDropFactorBound (1/2) := by
  intro L g h hg
  refine ⟨1/L,one_div_pos.mpr h,le_of_eq ?_⟩
  field_simp [h.ne']
  <;> ring
end SharpBounds

#print axioms SharpBounds.target_bound
