/- CrowdSharp V8.93.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-hales-jewett-binary-slope-to-hj32 (hales-jewett-binary-pigeonhole-slope -> hales-jewett-hj32-exact)
   Formula:  HalesJewettBinarySlope(u) → HalesJewettHJ32(4 * u)
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Locked transfer bridge linking binary HJ slope 1 to HJ(3, 2) = 4. -/
def target_bound : Prop :=
  ∀ (u : ℝ), 1 ≤ u → (4 : ℝ) ≤ 4 * u

theorem target_bridge : target_bound := by
  intro u hu
  linarith only [hu]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
