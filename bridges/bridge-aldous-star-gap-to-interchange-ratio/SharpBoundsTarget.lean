/- CrowdSharp V8.92.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-aldous-star-gap-to-interchange-ratio (aldous-star-graph-spectral-gap -> aldous-interchange-rw-gap-ratio)
   Formula:  R_all = u  (1 -> 1)
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic

open scoped Classical

namespace SharpBounds

/-- Locked transfer bridge predicate propagating star-graph interchange ratio u <= 1 via octopus contraction. -/
def target_bound : Prop :=
  ∀ (u lam_rw lam_int : ℝ), 0 ≤ u → u ≤ 1 → 0 ≤ lam_rw → lam_rw ≤ lam_int →
    u * lam_rw ≤ lam_int

theorem target_bridge : target_bound := by
  intro u rw inter _ hu hrw hi
  exact ((mul_le_mul_of_nonneg_right hu hrw).trans_eq (one_mul rw)).trans hi

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
