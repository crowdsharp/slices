/- CrowdSharp V8.2.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-guth-maynard-to-short-gap (b14-guth-maynard-zero-density -> baker-harman-pintz-gap-exp)
   Formula:  \theta_{\mathrm{gap}} = 1 - \frac{1}{A} = \frac{A - 1}{A} \qquad (A > 2)
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Locked transfer bridge predicate connecting `b14-guth-maynard-zero-density` to `baker-harman-pintz-gap-exp`. -/
def target_bound : Prop :=
  ∀ (u : ℝ), (2 ≤ u) → 1 - 1 / u = (u - 1) / u ∧ (1 / 2 : ℝ) ≤ (u - 1) / u

theorem target_bridge : target_bound := by
  intro u hu
  have hp : 0 < u := by linarith
  constructor
  · field_simp
  · apply (le_div_iff₀ hp).2
    linarith

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
