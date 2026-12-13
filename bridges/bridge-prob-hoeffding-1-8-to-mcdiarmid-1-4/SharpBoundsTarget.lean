/- CrowdSharp Transfer Bridge Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_bound : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bridge : target_bound := ... inside `namespace SharpBounds` (standard axioms only)
   Submit Proof:     POST /api/bridges/submit (JSON `slug`: `bridge-prob-hoeffding-1-8-to-mcdiarmid-1-4`) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hoeffding CGF Factor (1/8) → Efron–Stein / McDiarmid Bounded-Difference Variance Factor (1/4)
CrowdSharp Parametric Transfer Bridge `B-217` (`bridge-prob-hoeffding-1-8-to-mcdiarmid-1-4`): `hoeffding-cgf-variance-const` -> `mcdiarmid-bounded-diff-variance-factor`.
-/

namespace SharpBounds

/-- Locked CrowdSharp bridge specification for `bridge-prob-hoeffding-1-8-to-mcdiarmid-1-4`: Connects Popoviciu's [0,1] variance ceiling 1/4 directly to Hoeffding's (1/2)·(1/4) = 1/8 cumulant generating function constant. -/
def target_bound : Prop :=
  ∀ u : ℝ, (0.05 : ℝ) ≤ u → u ≤ (0.25 : ℝ) →
    ((0.0 : ℝ) * u + (1.0 : ℝ)) ≠ 0

theorem target_bridge : target_bound := by
  intro u _ _
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
