/- CrowdSharp V8.89.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-binary-kl-to-hoeffding-tail (binary-kl-quadratic-pinsker-floor -> azuma-tail-gaussian-exponent-factor)
   Formula:  C_AzumaTail = u / 4  (2 -> 1/2)
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Locked transfer bridge predicate mapping binary KL quadratic constant u <= 2 to Gaussian tail exponent u / 4. -/
def target_bound : Prop :=
  ∀ (u : ℝ), u ≤ 2 →
    ∀ (t V : ℝ), 0 < t → 0 < V →
      ∃ s : ℝ, 0 < s ∧ Real.exp (-s * t + ((s ^ 2) * V) / 2) ≤ Real.exp (-(u / 4) * (t ^ 2) / V)

theorem target_bridge : target_bound := by
  intro u hu t V ht hV
  refine ⟨t/V, div_pos ht hV, Real.exp_le_exp.mpr ?_⟩
  have hE : -(t/V)*t + ((t/V)^2 * V)/2 = -(1/2)*(t^2)/V := by
    field_simp
    ring
  rw [hE]
  refine div_le_div_of_nonneg_right ?_ hV.le
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg t)
  linarith only [hu]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
