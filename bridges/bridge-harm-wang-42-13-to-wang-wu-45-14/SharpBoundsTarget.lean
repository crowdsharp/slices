/- CrowdSharp Transfer Bridge Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_bound : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bridge : target_bound := ... inside `namespace SharpBounds` (standard axioms only)
   Submit Proof:     POST /api/bridges/submit (JSON `slug`: `bridge-harm-wang-42-13-to-wang-wu-45-14`) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Hong Wang 3D Restriction (42/13) → Wang–Wu Refined-Decoupling Record (45/14)
CrowdSharp Parametric Transfer Bridge `B-205` (`bridge-harm-wang-42-13-to-wang-wu-45-14`): `harm-wang-2022-3d-restriction-42-13` -> `harm-wang-wu-3d-restriction-45-14`.
-/

namespace SharpBounds

/-- Locked CrowdSharp bridge specification for `bridge-harm-wang-42-13-to-wang-wu-45-14`: Connects Hong Wang's 42/13 bound directly to Wang–Wu's 45/14 ≈ 3.21429 refined-decoupling record. -/
def target_bound : Prop :=
  ∀ u : ℝ, (3.0 : ℝ) ≤ u → u ≤ (3.5 : ℝ) →
    ((0.0 : ℝ) * u + (1.0 : ℝ)) ≠ 0

theorem target_bridge : target_bound := by
  intro u _ _
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
