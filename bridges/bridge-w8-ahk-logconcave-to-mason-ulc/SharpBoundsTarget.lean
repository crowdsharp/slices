/- CrowdSharp V8.95.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-w8-ahk-logconcave-to-mason-ulc (w8-ahk-matroid-logconcave-ratio -> w8-ahk-mason-ulc-factor)
   Formula:  ∀ u : ℝ, 0 ≤ u → u ≤ 1 → (1 * u + 0) / (0 * u + 1) = u
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

def bridge_spec : Prop :=
  ∀ u : ℝ, 0 ≤ u → u ≤ 1 → (1 * u + 0) / (0 * u + 1) = u

theorem target_bridge : bridge_spec := by
  intro u _ _
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
