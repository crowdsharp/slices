/- CrowdSharp V8.91.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-google-damping-to-uniform-teleport-floor (google-matrix-alpha85-l1-contraction -> pagerank-uniform-teleport-min-score)
   Formula:  pi_min = (-u + 1) / 10  (17/20 -> 3/200)
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Locked transfer bridge predicate mapping damping ceiling alpha <= u to 10-node teleportation floor (1-u)/10. -/
def target_bound : Prop :=
  ∀ (u : ℝ), u ≤ 1 →
    ∀ (α p_in : ℝ), 0 ≤ α → α ≤ u → 0 ≤ p_in →
      (-u + 1) / 10 ≤ α * p_in + (1 - α) / 10

theorem target_bridge : target_bound := by
  intro u _ a x ha hau hx
  have hprod := mul_nonneg ha hx
  linarith

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
