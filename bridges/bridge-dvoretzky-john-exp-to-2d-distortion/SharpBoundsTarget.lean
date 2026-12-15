/- CrowdSharp V8.93.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-dvoretzky-john-exp-to-2d-distortion (dvoretzky-john-distortion-exponent -> dvoretzky-2d-square-bm-distance)
   Formula:  JohnExponent(u) → Square2DBM(4 * u)
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Locked transfer bridge mapping John's exponent 1/2 to 2D squared distortion 2. -/
def target_bound : Prop :=
  ∀ (u : ℝ), (1 : ℝ) / 2 ≤ u → 2 ≤ 4 * u

theorem target_bridge : target_bound := by
  intro u h
  linarith only [h]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
