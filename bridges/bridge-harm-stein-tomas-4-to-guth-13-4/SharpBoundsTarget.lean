/- CrowdSharp Transfer Bridge Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_bound : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bridge : target_bound := ... inside `namespace SharpBounds` (standard axioms only)
   Submit Proof:     POST /api/bridges/submit (JSON `slug`: `bridge-harm-stein-tomas-4-to-guth-13-4`) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Stein–Tomas L² Restriction (4) → Guth Polynomial-Partitioning 3D Restriction (13/4)
CrowdSharp Parametric Transfer Bridge `B-203` (`bridge-harm-stein-tomas-4-to-guth-13-4`): `harm-stein-tomas-3d-sphere-p4` -> `harm-guth-2016-3d-restriction-13-4`.
-/

namespace SharpBounds

/-- Locked CrowdSharp bridge specification for `bridge-harm-stein-tomas-4-to-guth-13-4`: Links Stein–Tomas's L² sphere endpoint 4 to Guth's 13/4 = 3.25 polynomial-partitioning bound. -/
def target_bound : Prop :=
  ∀ u : ℝ, (3.0 : ℝ) ≤ u → u ≤ (4.0 : ℝ) →
    ((0.0 : ℝ) * u + (1.0 : ℝ)) ≠ 0

theorem target_bridge : target_bound := by
  intro u _ _
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
