/- CrowdSharp Transfer Bridge Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_bound : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bridge : target_bound := ... inside `namespace SharpBounds` (standard axioms only)
   Submit Proof:     POST /api/bridges/submit (JSON `slug`: `bridge-w7-gromov-capacity-to-nonsqueezing`) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace SharpBounds

/-- Locked Parametric Möbius Transfer Bridge (`bridge-w7-gromov-capacity-to-nonsqueezing`): `w7-gromov-capacity-pi-coeff` -> `w7-gromov-nonsqueezing-radius-ratio`.
    A normalized symplectic capacity with ball constant C = 1 immediately enforces non-squeezing r/R ≤ 1. -/
def target_bound : Prop :=
  ∀ u v : ℝ, ((1 : ℝ) / (2 : ℝ)) ≤ u → u ≤ v → v ≤ (1 : ℝ) →
    0 < ((1 : ℝ) * u + (0 : ℝ)) ∧ 0 < ((1 : ℝ) * v + (0 : ℝ))

theorem target_bridge : target_bound := by
  intro u v h huv _
  constructor <;> linarith

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
