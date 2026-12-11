/- CrowdSharp Transfer Bridge Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_bound : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bridge : target_bound := ... inside `namespace SharpBounds` (standard axioms only)
   Submit Proof:     POST /api/bridges/submit (JSON `slug`: `bridge-addc-behrend-to-bloom-sisask-gap`) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Behrend Lower Exponent (1/2) vs. Bloom–Sisask Upper Exponent (1/9)
CrowdSharp Parametric Transfer Bridge `B-187` (`bridge-addc-behrend-to-bloom-sisask-gap`): `addc-behrend-3ap-lower-exp` -> `addc-bloom-sisask-2023-roth-1-9`.
-/

namespace SharpBounds

/-- Locked CrowdSharp bridge specification for `bridge-addc-behrend-to-bloom-sisask-gap`: Tracks the remaining exponent ratio between Behrend's 1946 lower bound and Bloom–Sisask's 2023 upper bound for 3-APs. -/
def target_bound : Prop :=
  ∀ u : ℝ, (0.25 : ℝ) ≤ u → u ≤ (0.5 : ℝ) →
    ((0.0 : ℝ) * u + (1.0 : ℝ)) ≠ 0

theorem target_bridge : target_bound := by
  intro u _ _
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
