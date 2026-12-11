/- CrowdSharp V8.95.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-w8-ew-kl-const-to-deg-slope (w8-elias-williamson-kl-const-term -> w8-elias-williamson-kl-deg-ratio)
   Formula:  ∀ u : ℝ, 1 ≤ u → u ≤ 2 → (1 * u + 0) / (0 * u + 2) = u / 2
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

def bridge_spec : Prop :=
  ∀ u : ℝ, 1 ≤ u → u ≤ 2 → (1 * u + 0) / (0 * u + 2) = u / 2

theorem target_bridge : bridge_spec := by
  intro u _ _
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
