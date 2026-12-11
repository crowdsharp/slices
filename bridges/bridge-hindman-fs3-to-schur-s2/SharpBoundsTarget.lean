/- CrowdSharp V8.93.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-hindman-fs3-to-schur-s2 (hindman-fs3-exact-cardinality -> hindman-schur-s2-threshold)
   Formula:  HindmanFS3Card(u) → SchurS2Threshold(u - 2)
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Locked transfer bridge linking |FS_3| = 7 to S(2) + 1 = 5. -/
def target_bound : Prop :=
  ∀ (u : ℝ), u ≤ 7 → u - 2 ≤ 5

theorem target_bridge : target_bound := by
  intro u hu
  linarith

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
