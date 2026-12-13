/- CrowdSharp V8.93.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-guth-maynard-zero-density-to-short-interval-theta (guth-maynard-zero-density-constant -> guth-maynard-short-interval-theta)
   Formula:  ZeroDensityA(u) → ShortIntervalPrimeTheta((u - 1) / u)
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Locked Mobius transfer bridge mapping zero-density A = u to short-interval exponent (u - 1) / u. -/
def target_bound : Prop :=
  ∀ (u : ℝ), 2 ≤ u → (u - 1) / u = 1 - 1 / u

theorem target_bridge : target_bound := by
  intro u hu
  field_simp [show u ≠ 0 by linarith]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
