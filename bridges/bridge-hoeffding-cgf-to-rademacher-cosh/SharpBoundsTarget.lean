/- CrowdSharp V8.88.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-hoeffding-cgf-to-rademacher-cosh (hoeffding-cgf-variance-const -> rademacher-cosh-exp-factor)
   Formula:  C_cosh = 4 * u  (1/8 -> 1/2)
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Locked transfer bridge predicate connecting `hoeffding-cgf-variance-const` to `rademacher-cosh-exp-factor`. -/
def target_bound : Prop :=
  ∀ (u : ℝ),
    (∀ (μ η : ℝ), 0 ≤ μ → μ ≤ 1 →
      Real.log ((1 - μ) + μ * Real.exp (-η)) + η * μ ≤ u * (η ^ 2)) →
    (∀ x : ℝ, (Real.exp x + Real.exp (-x)) / 2 ≤ Real.exp ((4 * u) * (x ^ 2)))

theorem target_bridge : target_bound := by
  intro u hu x
  have h := hu (1/2) (2*x) (by norm_num) (by norm_num)
  have heq : (Real.exp x + Real.exp (-x))/2 =
      ((1-1/2) + (1/2)*Real.exp (-(2*x))) * Real.exp x := by
    have he : Real.exp (-(2*x)) * Real.exp x = Real.exp (-x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [add_mul,mul_assoc,he]
    ring
  have hp : 0 < (1-1/2 : ℝ) + (1/2)*Real.exp (-(2*x)) := by positivity
  apply (Real.log_le_iff_le_exp (by positivity)).1
  rw [heq, Real.log_mul hp.ne' (Real.exp_pos x).ne', Real.log_exp]
  nlinarith only [h]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
