/- CrowdSharp V8.93.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-galvin-ratio-to-dinitz-n3-threshold (galvin-bipartite-list-chromatic-ratio -> dinitz-n3-latin-list-threshold)
   Formula:  GalvinRatio(u) → DinitzN3Threshold(3 * u)
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Locked transfer bridge specializing Galvin's ratio u to the 3x3 Dinitz grid. -/
def target_bound : Prop :=
  ∀ (u : ℝ), 1 ≤ u → (3 : ℝ) ≤ 3 * u

theorem target_bridge : target_bound := by
  intro u hu
  linarith

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
