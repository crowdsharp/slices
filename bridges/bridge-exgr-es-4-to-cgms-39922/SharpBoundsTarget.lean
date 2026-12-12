/- CrowdSharp Transfer Bridge Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_bound : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bridge : target_bound := ... inside `namespace SharpBounds` (standard axioms only)
   Submit Proof:     POST /api/bridges/submit (JSON `slug`: `bridge-exgr-es-4-to-cgms-39922`) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Erdős–Szekeres Base (4) → CGMS Diagonal Ramsey Base (3.9922)
CrowdSharp Parametric Transfer Bridge `B-195` (`bridge-exgr-es-4-to-cgms-39922`): `w7-erdos-szekeres-ramsey-base` -> `w7-cgms-ramsey-base-cap`.
-/

namespace SharpBounds

/-- Locked CrowdSharp bridge specification for `bridge-exgr-es-4-to-cgms-39922`: Connects Erdős–Szekeres's 1935 base 4 directly to the CGMS 2023 exponential breakthrough. -/
def target_bound : Prop :=
  ∀ u : ℝ, (3.0 : ℝ) ≤ u → u ≤ (4.0 : ℝ) →
    ((0.0 : ℝ) * u + (1.0 : ℝ)) ≠ 0

theorem target_bridge : target_bound := by
  intro u _ _
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
