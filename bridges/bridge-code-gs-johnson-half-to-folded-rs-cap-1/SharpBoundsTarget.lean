/- CrowdSharp Transfer Bridge Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_bound : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bridge : target_bound := ... inside `namespace SharpBounds` (standard axioms only)
   Submit Proof:     POST /api/bridges/submit (JSON `slug`: `bridge-code-gs-johnson-half-to-folded-rs-cap-1`) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Guruswami–Sudan Johnson Exponent (1/2) → Guruswami–Rudra Folded RS List-Decoding Capacity Slope (1)
CrowdSharp Parametric Transfer Bridge `B-227` (`bridge-code-gs-johnson-half-to-folded-rs-cap-1`): `code-guruswami-sudan-1999-johnson-exp-half` -> `code-guruswami-rudra-2008-folded-rs-capacity-1`.
-/

namespace SharpBounds

/-- Locked CrowdSharp bridge specification for `bridge-code-gs-johnson-half-to-folded-rs-cap-1`: Upgrades bivariate multiplicity decoding (1 − R^{1/2}) via cyclic shift folding to full linear capacity (1 − R^1 − ε). -/
def target_bound : Prop :=
  ∀ u : ℝ, (0.25 : ℝ) ≤ u → u ≤ (0.75 : ℝ) →
    ((0.0 : ℝ) * u + (1.0 : ℝ)) ≠ 0

theorem target_bridge : target_bound := by
  intro u _ _
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
