/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.Sausage5dK3TriangleVsLineMarginBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : Sausage5dK3TriangleVsLineMarginBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under sa/sausage-5d-k3-triangle-vs-line-margin/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Real.Pi.Bounds

open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — 5D k = 3 Touching Triangle vs. Straight Sausage Volume Excess Ratio (Why ℝ⁵ Prefers the Straight Sausage at k = 3!) (`sausage-5d-k3-triangle-vs-line-margin`):
    Exact 5D Steiner volume excess C <= (4*sqrt(3)/3)*pi - pi^2/2 by which the 3-ball straight sausage beats the equilateral triangle in R^5. -/
def Sausage5dK3TriangleVsLineMarginBound (C : ℝ) : Prop :=
  C ≤ ((4 * Real.sqrt 3 / 3) * Real.pi) - ((Real.pi ^ 2) / 2)

theorem target_bound : Sausage5dK3TriangleVsLineMarginBound (2320395256392192092 / 1000000000000000000 : ℝ) := by
  change (2320395256392192092 / 1000000000000000000 : ℝ) ≤
    (4 * Real.sqrt 3 / 3) * Real.pi - Real.pi ^ 2 / 2
  have hs : (1.73205080756887729352 : ℝ) ≤ Real.sqrt 3 :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hp := mul_le_mul hs Real.pi_gt_d20.le (by norm_num) (Real.sqrt_nonneg 3)
  have hq := mul_self_le_mul_self Real.pi_nonneg Real.pi_lt_d20.le
  nlinarith only [hp,hq]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
