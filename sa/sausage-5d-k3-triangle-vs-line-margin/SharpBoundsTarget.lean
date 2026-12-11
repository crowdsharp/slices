import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Pow

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.Sausage5dK3TriangleVsLineMarginBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : Sausage5dK3TriangleVsLineMarginBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sa/sausage-5d-k3-triangle-vs-line-margin/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — 5D k = 3 Touching Triangle vs. Straight Sausage Volume Excess Ratio (Why ℝ⁵ Prefers the Straight Sausage at k = 3!) (`sausage-5d-k3-triangle-vs-line-margin`):
    Exact 5D Steiner volume excess C <= (4*sqrt(3)/3)*pi - pi^2/2 by which the 3-ball straight sausage beats the equilateral triangle in R^5. -/
def Sausage5dK3TriangleVsLineMarginBound (C : ℝ) : Prop :=
  C ≤ ((4 * Real.sqrt 3 / 3) * Real.pi) - ((Real.pi ^ 2) / 2)

theorem target_bound : Sausage5dK3TriangleVsLineMarginBound (2.32) := by
  change (2.32 : ℝ) ≤ _
  have hs : (1.732050807 : ℝ) ≤ Real.sqrt 3 := by
    by_contra! hh
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    have := mul_self_lt_mul_self (Real.sqrt_nonneg 3) hh
    nlinarith
  have hp₁ : (3.141592653 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d20]
  have hp₂ : Real.pi ≤ 3.141592654 := by linarith [Real.pi_lt_d20]
  have hprod := mul_le_mul (show (4 * 1.732050807 / 3 : ℝ) ≤ 4 * Real.sqrt 3 / 3 by linarith)
    hp₁ (by norm_num) (by linarith [Real.sqrt_nonneg 3])
  have hsq := mul_self_le_mul_self Real.pi_pos.le hp₂
  nlinarith only [hprod, hsq]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
