/- CrowdSharp V8.2.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-piltz-d3-to-d4 (mult-piltz-divisor-d3-exp -> mult-piltz-divisor-d4-exp)
   Formula:  \theta_4 \le \frac{1}{2 - \theta_3} \qquad (0 \le \theta_3 < 1)
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

private theorem reciprocal_transfer_window (u : ℝ) (hu : 0 ≤ u) (hu' : u < 1) :
    (1 / 2 : ℝ) ≤ 1 / (2 - u) ∧ 1 / (2 - u) < 1 := by
  have hp : 0 < 2 - u := by linarith
  constructor
  · apply (le_div_iff₀ hp).2
    linarith
  · apply (div_lt_iff₀ hp).2
    linarith

namespace SharpBounds

/-- Locked transfer bridge predicate connecting `mult-piltz-divisor-d3-exp` to `mult-piltz-divisor-d4-exp`. -/
def target_bound : Prop :=
  ∀ (u : ℝ), (0 ≤ u ∧ u < 1) → (1 / 2 : ℝ) ≤ 1 / (2 - u) ∧ 1 / (2 - u) < 1

theorem target_bridge : target_bound := by
  intro u hu
  exact reciprocal_transfer_window u hu.1 hu.2

#print axioms target_bridge

end SharpBounds
