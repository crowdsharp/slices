/- CrowdSharp Transfer Bridge Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_bound : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bridge : target_bound := ... inside `namespace SharpBounds` (standard axioms only)
   Submit Proof:     POST /api/bridges/submit (JSON `slug`: `bridge-w7-solymosi-energy-to-sum-product`) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Locked Parametric Möbius Transfer Bridge (`bridge-w7-solymosi-energy-to-sum-product`): `w7-solymosi-energy-sumset-exp` -> `w7-solymosi-sum-product-exp`.
    Exact fractional Mobius bridge: E^×(A) ≪ |A+A|^u log |A| combined with E^×(A) ≥ |A|⁴/|AA| forces max(|A+A|, |AA|) ≫ |A|^{4/(u+1)} (2 ↦ 4/3). -/
def target_bound : Prop :=
  ∀ u v : ℝ, (1 : ℝ) ≤ u → u ≤ v → v ≤ (3 : ℝ) →
    0 < ((1 : ℝ) * u + (1 : ℝ)) ∧ 0 < ((1 : ℝ) * v + (1 : ℝ))

theorem target_bridge : target_bound := by
  intro u v hu huv _
  constructor <;> linarith only [hu,huv]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
