/- CrowdSharp V8.90.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-bhatia-davis-to-popoviciu-variance (bhatia-davis-variance-envelope-factor -> popoviciu-bounded-variance-const)
   Formula:  C_Popoviciu = u / 4  (1 -> 1/4)
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Locked transfer bridge predicate mapping Bhatia-Davis factor u to Popoviciu interval variance constant u / 4. -/
def target_bound : Prop :=
  ∀ (u : ℝ), 0 ≤ u →
    ∀ (m M mu v : ℝ), m ≤ mu → mu ≤ M →
      v ≤ u * ((M - mu) * (mu - m)) →
      v ≤ (u / 4) * ((M - m) ^ 2)

theorem target_bridge : target_bound := by
  intro u hu m M mu v _ _ hv
  have h : (M - mu) * (mu - m) ≤ (M - m)^2 / 4 := by
    nlinarith only [sq_nonneg (M + m - 2 * mu)]
  have hg := mul_le_mul_of_nonneg_left h hu
  nlinarith only [hv,hg]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
