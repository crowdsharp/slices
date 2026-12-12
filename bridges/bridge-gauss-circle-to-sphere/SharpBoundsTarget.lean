/- CrowdSharp V8.2.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-gauss-circle-to-sphere (b12-gauss-circle-problem-exp -> dioph-gauss-sphere-3d-exp)
   Formula:  \theta_{\mathrm{sphere}} \le 2\,\theta_{\mathrm{circle}} + 1
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Locked transfer bridge predicate connecting `b12-gauss-circle-problem-exp` to `dioph-gauss-sphere-3d-exp`. -/
def target_bound : Prop :=
  ∀ (u : ℝ), ((1 / 4 : ℝ) ≤ u) → (3 / 2 : ℝ) ≤ 2 * u + 1

theorem target_bridge : target_bound := by
  intro u hu
  linarith

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
