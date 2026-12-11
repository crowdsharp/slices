/- CrowdSharp Transfer Bridge Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_bound : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bridge : target_bound := ... inside `namespace SharpBounds` (standard axioms only)
   Submit Proof:     POST /api/bridges/submit (JSON `slug`: `bridge-w7-bv-theta-to-large-sieve`) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Locked Parametric Möbius Transfer Bridge (`bridge-w7-bv-theta-to-large-sieve`): `w7-bombieri-vinogradov-theta-half` -> `w7-large-sieve-montgomery-vaughan`.
    Links Bombieri–Vinogradov's unconditional θ = 1/2 to Montgomery–Vaughan's exact Large Sieve constant 1. -/
def target_bound : Prop :=
  ∀ u v : ℝ, ((1 : ℝ) / (2 : ℝ)) ≤ u → u ≤ v → v ≤ (1 : ℝ) →
    0 < ((2 : ℝ) * u + (0 : ℝ)) ∧ 0 < ((2 : ℝ) * v + (0 : ℝ))

theorem target_bridge : target_bound := by
  intro u v hu huv _
  constructor <;> linarith

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
