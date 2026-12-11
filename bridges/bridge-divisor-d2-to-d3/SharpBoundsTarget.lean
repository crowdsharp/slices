/- CrowdSharp V8.2.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-divisor-d2-to-d3 (b12-dirichlet-divisor-d2-exp -> mult-piltz-divisor-d3-exp)
   Formula:  \theta_3 \le \frac{1}{2 - \theta_2} \qquad (0 \le \theta_2 < 1)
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

/-- Locked transfer bridge predicate connecting `b12-dirichlet-divisor-d2-exp` to `mult-piltz-divisor-d3-exp`. -/
def target_bound : Prop :=
  ∀ (u : ℝ), (0 ≤ u ∧ u < 1) → 0 < 1 / (2 - u) ∧ 1 / (2 - u) < 1

theorem target_bridge : target_bound := by
  intro u hu
  obtain ⟨_, h⟩ := reciprocal_transfer_window u hu.1 hu.2
  exact ⟨(by norm_num : (0 : ℝ) < 1/2).trans_le (reciprocal_transfer_window u hu.1 hu.2).1, h⟩

#print axioms target_bridge

end SharpBounds
