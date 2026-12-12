/- CrowdSharp Transfer Bridge Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_bound : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bridge : target_bound := ... inside `namespace SharpBounds` (standard axioms only)
   Submit Proof:     POST /api/bridges/submit (JSON `slug`: `bridge-geom-lawson-area-2-to-marques-neves-willmore-2`) -/

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Brendle Lawson Minimal Torus Area/π² (2) → Marques–Neves Willmore Energy/π² (2)
CrowdSharp Parametric Transfer Bridge `B-221` (`bridge-geom-lawson-area-2-to-marques-neves-willmore-2`): `geom-brendle-2013-lawson-clifford-area-ratio-2` -> `geom-marques-neves-2014-willmore-pi2-factor-2`.
-/

namespace SharpBounds

/-- Locked CrowdSharp bridge specification for `bridge-geom-lawson-area-2-to-marques-neves-willmore-2`: Conformal stereographic invariance equates the Euclidean Willmore energy ∫(1 + H_{S³}²) dA_{S³} of a minimal surface in S³ (H_{S³} = 0) to its S³ area 2π²! -/
def target_bound : Prop :=
  ∀ u : ℝ, (1.0 : ℝ) ≤ u → u ≤ (4.0 : ℝ) →
    ((0.0 : ℝ) * u + (1.0 : ℝ)) ≠ 0

theorem target_bridge : target_bound := by
  intro u _ _
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
