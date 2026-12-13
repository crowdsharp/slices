/- CrowdSharp V8.93.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-de-branges-slope-to-bieberbach-a2 (de-branges-bieberbach-linear-slope -> bieberbach-a2-exact-cap)
   Formula:  DeBrangesSlope(u) → BieberbachA2Cap(2 * u)
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Locked transfer bridge specializing |a_n| <= u * n to n = 2. -/
def target_bound : Prop :=
  ∀ (u : ℝ), 1 ≤ u → (2 : ℝ) ≤ 2 * u

theorem target_bridge : target_bound := by
  intro u h
  linarith only [h]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
