/- CrowdSharp Transfer Bridge Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_bound : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bridge : target_bound := ... inside `namespace SharpBounds` (standard axioms only)
   Submit Proof:     POST /api/bridges/submit (JSON `slug`: `bridge-prob-kk-lower-1-to-bell-upper-8`) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Kahn–Kalai First-Moment Floor (1) → Bell Certified Upper Constant (8)
CrowdSharp Parametric Transfer Bridge `B-214` (`bridge-prob-kk-lower-1-to-bell-upper-8`): `kahn-kalai-first-moment-lower-ratio` -> `w8-park-pham-kk-const-8`.
-/

namespace SharpBounds

/-- Locked CrowdSharp bridge specification for `bridge-prob-kk-lower-1-to-bell-upper-8`: Brackets the universal Kahn–Kalai constant ratio between the Markov first-moment floor 1 and Bell's upper bound 8. -/
def target_bound : Prop :=
  ∀ u : ℝ, (0.5 : ℝ) ≤ u → u ≤ (2.0 : ℝ) →
    ((0.0 : ℝ) * u + (1.0 : ℝ)) ≠ 0

theorem target_bridge : target_bound := by
  intro u _ _
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
