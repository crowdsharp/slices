/- CrowdSharp Transfer Bridge Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_bound : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bridge : target_bound := ... inside `namespace SharpBounds` (standard axioms only)
   Submit Proof:     POST /api/bridges/submit (JSON `slug`: `bridge-exgr-mantel-to-turan-k4`) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Mantel K₃-Free Density (1/4) → Turán K₄-Free Density (1/3)
CrowdSharp Parametric Transfer Bridge `B-198` (`bridge-exgr-mantel-to-turan-k4`): `mantel-triangle-free-density` -> `turan-k4-free-density`.
-/

namespace SharpBounds

/-- Locked CrowdSharp bridge specification for `bridge-exgr-mantel-to-turan-k4`: Connects Mantel's triangle-free density 1/4 to Turán's K₄-free density 1/3. -/
def target_bound : Prop :=
  ∀ u : ℝ, (0.2 : ℝ) ≤ u → u ≤ (0.35 : ℝ) →
    ((0.0 : ℝ) * u + (1.0 : ℝ)) ≠ 0

theorem target_bridge : target_bound := by
  intro u _ _
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
