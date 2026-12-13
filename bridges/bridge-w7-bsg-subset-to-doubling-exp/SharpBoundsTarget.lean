/- CrowdSharp Transfer Bridge Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_bound : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bridge : target_bound := ... inside `namespace SharpBounds` (standard axioms only)
   Submit Proof:     POST /api/bridges/submit (JSON `slug`: `bridge-w7-bsg-subset-to-doubling-exp`) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Locked Parametric Möbius Transfer Bridge (`bridge-w7-bsg-subset-to-doubling-exp`): `w7-bsg-schoen-subset-exp` -> `w7-bsg-schoen-doubling-exp`.
    Links Schoen's subset-size exponent 1 to his 4-step path-counting doubling exponent 4. -/
def target_bound : Prop :=
  ∀ u v : ℝ, (1 : ℝ) ≤ u → u ≤ v → v ≤ (2 : ℝ) →
    0 < ((0 : ℝ) * u + (1 : ℝ)) ∧ 0 < ((0 : ℝ) * v + (1 : ℝ))

theorem target_bridge : target_bound := by
  intro u v hu huv _
  constructor <;> linarith only [hu,huv]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
