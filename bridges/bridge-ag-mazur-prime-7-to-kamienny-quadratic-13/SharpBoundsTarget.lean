/- CrowdSharp Transfer Bridge Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_bound : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bridge : target_bound := ... inside `namespace SharpBounds` (standard axioms only)
   Submit Proof:     POST /api/bridges/submit (JSON `slug`: `bridge-ag-mazur-prime-7-to-kamienny-quadratic-13`) -/

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Mazur Max Rational Torsion Prime (7) → Kamienny Max Quadratic-Field Torsion Prime (13)
CrowdSharp Parametric Transfer Bridge `B-235` (`bridge-ag-mazur-prime-7-to-kamienny-quadratic-13`): `ag-mazur-1977-elliptic-torsion-max-prime-7` -> `ag-kamienny-kenku-momose-quadratic-torsion-prime-13`.
-/

namespace SharpBounds

/-- Locked CrowdSharp bridge specification for `bridge-ag-mazur-prime-7-to-kamienny-quadratic-13`: Steps from rational points on X₁(p) (p_max(1) = 7) to quadratic points on Sym² X₁(p) (p_max(2) = 13). -/
def target_bound : Prop :=
  ∀ u : ℝ, (5.0 : ℝ) ≤ u → u ≤ (11.0 : ℝ) →
    ((0.0 : ℝ) * u + (1.0 : ℝ)) ≠ 0

theorem target_bridge : target_bound := by
  intro u _ _
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
