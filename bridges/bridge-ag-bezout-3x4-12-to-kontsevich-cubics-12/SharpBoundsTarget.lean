/- CrowdSharp Transfer Bridge Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_bound : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bridge : target_bound := ... inside `namespace SharpBounds` (standard axioms only)
   Submit Proof:     POST /api/bridges/submit (JSON `slug`: `bridge-ag-bezout-3x4-12-to-kontsevich-cubics-12`) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Bézout Cubic-Quartic Plane Intersection (12) → Zeuthen–Kontsevich Rational Nodal Plane Cubics (12)
CrowdSharp Parametric Transfer Bridge `B-232` (`bridge-ag-bezout-3x4-12-to-kontsevich-cubics-12`): `b77-bezout-3x4` -> `ag-kontsevich-1994-rational-plane-cubics-12`.
-/

namespace SharpBounds

/-- Locked CrowdSharp bridge specification for `bridge-ag-bezout-3x4-12-to-kontsevich-cubics-12`: Discriminant hypersurface of plane cubics has degree 12 = 3 · 4, intersecting a generic ℙ¹ pencil (through 8 points) in 12 nodal rational cubics! -/
def target_bound : Prop :=
  ∀ u : ℝ, (4.0 : ℝ) ≤ u → u ≤ (24.0 : ℝ) →
    ((0.0 : ℝ) * u + (1.0 : ℝ)) ≠ 0

theorem target_bridge : target_bound := by
  intro u _ _
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
