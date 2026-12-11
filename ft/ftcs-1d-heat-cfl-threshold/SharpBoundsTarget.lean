import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — 1D Explicit Heat FTCS Maximum-Principle CFL Limit r = Δt / Δx² (`ftcs-1d-heat-cfl-threshold`):
    Exact sharp 1D explicit heat-equation CFL stability threshold C = 1/2. -/
def Ftcs1dHeatCflThresholdBound (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ (r uL uC uR B : ℝ),
    0 ≤ r → r ≤ C → 0 ≤ B → |uL| ≤ B → |uC| ≤ B → |uR| ≤ B →
    |(1 - 2 * r) * uC + r * uL + r * uR| ≤ B

end SharpBounds

namespace SharpBounds
theorem target_bound : Ftcs1dHeatCflThresholdBound (1/2) := by
  refine ⟨by norm_num,?_⟩
  intro r l c t B hr hr1 _ hl hc ht
  have hc0 : 0≤1-2*r := by linarith
  apply abs_le.mpr
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hl).1 hr, mul_le_mul_of_nonneg_left (abs_le.mp hc).1 hc0, mul_le_mul_of_nonneg_left (abs_le.mp ht).1 hr]
  · linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hl).2 hr, mul_le_mul_of_nonneg_left (abs_le.mp hc).2 hc0, mul_le_mul_of_nonneg_left (abs_le.mp ht).2 hr]
end SharpBounds

#print axioms SharpBounds.target_bound
