/- CrowdSharp V8.95.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-w8-park-pham-lower-to-bell-8 (w8-park-pham-lower-ratio-1 -> w8-park-pham-kk-const-8)
   Formula:  ∀ u : ℝ, 1/2 ≤ u → u ≤ 1 → (8 * u + 0) / (0 * u + 1) = 8 * u
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

def bridge_spec : Prop :=
  ∀ u : ℝ, (1 / 2 : ℝ) ≤ u → u ≤ 1 → (8 * u + 0) / (0 * u + 1) = 8 * u

theorem target_bridge : bridge_spec := by
  intro u _ _
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
