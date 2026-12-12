/- CrowdSharp Transfer Bridge Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_bound : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bridge : target_bound := ... inside `namespace SharpBounds` (standard axioms only)
   Submit Proof:     POST /api/bridges/submit (JSON `slug`: `bridge-ag-bs-2selmer-3-to-5selmer-6`) -/

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Bhargava–Shankar Average 2-Selmer Size (3) → Average 5-Selmer Size (6)
CrowdSharp Parametric Transfer Bridge `B-233` (`bridge-ag-bs-2selmer-3-to-5selmer-6`): `ag-bhargava-shankar-2015-2selmer-avg-3` -> `ag-bhargava-shankar-2015-5selmer-avg-6`.
-/

namespace SharpBounds

/-- Locked CrowdSharp bridge specification for `bridge-ag-bs-2selmer-3-to-5selmer-6`: Doubles the exact Selmer average from σ(2) = 3 to σ(5) = 6 while slashing the average-rank upper bound from 1.50 down to 0.885. -/
def target_bound : Prop :=
  ∀ u : ℝ, (1.0 : ℝ) ≤ u → u ≤ (6.0 : ℝ) →
    ((0.0 : ℝ) * u + (1.0 : ℝ)) ≠ 0

theorem target_bridge : target_bound := by
  intro u _ _
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
