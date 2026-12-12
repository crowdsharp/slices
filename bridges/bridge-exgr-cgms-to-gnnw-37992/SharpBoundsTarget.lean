/- CrowdSharp Transfer Bridge Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_bound : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bridge : target_bound := ... inside `namespace SharpBounds` (standard axioms only)
   Submit Proof:     POST /api/bridges/submit (JSON `slug`: `bridge-exgr-cgms-to-gnnw-37992`) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# CGMS Diagonal Ramsey Base (3.9922) → GNNW 2024 Sharpening (3.7992)
CrowdSharp Parametric Transfer Bridge `B-196` (`bridge-exgr-cgms-to-gnnw-37992`): `w7-cgms-ramsey-base-cap` -> `exgr-gnnw-2024-diag-ramsey-base`.
-/

namespace SharpBounds

/-- Locked CrowdSharp bridge specification for `bridge-exgr-cgms-to-gnnw-37992`: Links CrowdSharp's CGMS 3.9922 record directly to Gupta–Ndiaye–Norin–Wei's 2024 sharpening 3.7992. -/
def target_bound : Prop :=
  ∀ u : ℝ, (3.5 : ℝ) ≤ u → u ≤ (4.0 : ℝ) →
    ((0.0 : ℝ) * u + (1.0 : ℝ)) ≠ 0

theorem target_bridge : target_bound := by
  intro u _ _
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
