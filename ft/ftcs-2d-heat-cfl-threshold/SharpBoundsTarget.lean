import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — 2D Explicit 5-Point Heat FTCS Maximum-Principle CFL Limit (`ftcs-2d-heat-cfl-threshold`):
    Exact sharp 2D 5-point explicit heat-equation CFL threshold C = 1/4. -/
def Ftcs2dHeatCflThresholdBound (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ (r u0 uN uS uE uW B : ℝ),
    0 ≤ r → r ≤ C → 0 ≤ B → |u0| ≤ B → |uN| ≤ B → |uS| ≤ B → |uE| ≤ B → |uW| ≤ B →
    |(1 - 4 * r) * u0 + r * (uN + uS + uE + uW)| ≤ B

end SharpBounds

namespace SharpBounds
theorem target_bound : Ftcs2dHeatCflThresholdBound (1/4) := by
  refine ⟨by norm_num,?_⟩
  intro r c n s e w B hr hr1 _ hc hn hs he hw
  have hc0 : 0≤1-4*r := by linarith
  apply abs_le.mpr
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hc).1 hc0, mul_le_mul_of_nonneg_left (abs_le.mp hn).1 hr, mul_le_mul_of_nonneg_left (abs_le.mp hs).1 hr, mul_le_mul_of_nonneg_left (abs_le.mp he).1 hr, mul_le_mul_of_nonneg_left (abs_le.mp hw).1 hr]
  · linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hc).2 hc0, mul_le_mul_of_nonneg_left (abs_le.mp hn).2 hr, mul_le_mul_of_nonneg_left (abs_le.mp hs).2 hr, mul_le_mul_of_nonneg_left (abs_le.mp he).2 hr, mul_le_mul_of_nonneg_left (abs_le.mp hw).2 hr]
end SharpBounds

#print axioms SharpBounds.target_bound
