/- CrowdSharp Transfer Bridge Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_bound : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bridge : target_bound := ... inside `namespace SharpBounds` (standard axioms only)
   Submit Proof:     POST /api/bridges/submit (JSON `slug`: `bridge-opt-john-symmetric-half-to-nonsymmetric-simplex-1`) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Symmetric John Ellipsoid Exponent (1/2) → General Non-Symmetric Simplex John Ellipsoid Exponent (1)
CrowdSharp Parametric Transfer Bridge `B-250` (`bridge-opt-john-symmetric-half-to-nonsymmetric-simplex-1`): `w7-john-symmetric-dilation-exp` -> `opt-john-1948-nonsymmetric-ellipsoid-dim-exp-1`.
-/

namespace SharpBounds

/-- Locked CrowdSharp bridge specification for `bridge-opt-john-symmetric-half-to-nonsymmetric-simplex-1`: Dropping central symmetry K = −K doubles Fritz John's worst-case ellipsoid rounding exponent from 1/2 (hypercube) to 1 (regular d-simplex). -/
def target_bound : Prop :=
  ∀ u : ℝ, (0.25 : ℝ) ≤ u → u ≤ (1.0 : ℝ) →
    ((0.0 : ℝ) * u + (1.0 : ℝ)) ≠ 0

theorem target_bridge : target_bound := by
  intro u _ _
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
