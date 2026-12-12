/- CrowdSharp Transfer Bridge Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_bound : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bridge : target_bound := ... inside `namespace SharpBounds` (standard axioms only)
   Submit Proof:     POST /api/bridges/submit (JSON `slug`: `bridge-erg-sharkovskii-real-3-to-poonen-rational-3`) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Sharkovskii Real Interval Apex Chaos Period (3) → Poonen Rational Quadratic Maximum Period Over ℚ (3)
CrowdSharp Parametric Transfer Bridge `B-243` (`bridge-erg-sharkovskii-real-3-to-poonen-rational-3`): `erg-sharkovskii-li-yorke-1964-apex-period-3` -> `erg-poonen-1998-quadratic-rational-period-cap-3`.
-/

namespace SharpBounds

/-- Locked CrowdSharp bridge specification for `bridge-erg-sharkovskii-real-3-to-poonen-rational-3`: Period 3 is simultaneously the real threshold that unleashes ALL integer periods on ℝ and the arithmetic ceiling beyond which NO rational cycles exist for z² + c on ℙ¹(ℚ)! -/
def target_bound : Prop :=
  ∀ u : ℝ, (1.0 : ℝ) ≤ u → u ≤ (5.0 : ℝ) →
    ((0.0 : ℝ) * u + (1.0 : ℝ)) ≠ 0

theorem target_bridge : target_bound := by
  intro u _ _
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
