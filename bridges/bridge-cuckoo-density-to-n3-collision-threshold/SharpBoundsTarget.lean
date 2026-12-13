/- CrowdSharp V8.91.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-cuckoo-density-to-n3-collision-threshold (cuckoo-pseudoforest-density-cap -> cuckoo-n3-m4-bicyclic-collision-excess)
   Formula:  m_coll = 3 * u + 1  (1 -> 4)
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Locked transfer bridge predicate mapping Cuckoo load cap m/3 <= u to collision threshold m >= 3u + 1. -/
def target_bound : Prop :=
  ∀ (u : ℝ), 1 ≤ u →
    ∀ (m : ℝ), 3 * u + 1 ≤ m → ¬ (m / 3 ≤ u)

theorem target_bridge : target_bound := by
  intro u _ m h hle
  linarith

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
