import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (x y : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-bsc-noise-capacity`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Binary Symmetric Channel Frontier: Crossover Noise p vs. Capacity 1 - H_2(p) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  0 < x ∧ x < (1 : ℝ) / 2 ∧ 0 < y ∧ ∀ p ∈ Set.Icc x ((1 : ℝ) / 2), 0 ≤ 1 + (p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2 ∧ y ≤ 1 + (x * Real.log x + (1 - x) * Real.log (1 - x)) / Real.log 2

theorem target_point : pareto_pred (1/4) (18872187/100000000) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro p _
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · have h := Real.binEntropy_le_log_two (p := p)
    rw [Real.binEntropy, Real.log_inv, Real.log_inv] at h
    have hdiv : (-1 : ℝ) ≤ (p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2 :=
      (le_div_iff₀ hlog).mpr (by linarith only [h])
    linarith only [hdiv]
  · have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
      norm_num
    have h1 : Real.log (1/4 : ℝ) = -(2 * Real.log 2) := by
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, h4, zero_sub]
    have h3 : Real.log (3/4 : ℝ) = Real.log 3 - 2 * Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num), h4]
    rw [show (1 - 1/4 : ℝ) = 3/4 by norm_num, h1, h3]
    have hc : ((18872187/100000000 : ℝ) - 1) ≤
        ((1/4 : ℝ) * -(2 * Real.log 2) + (3/4 : ℝ) * (Real.log 3 - 2 * Real.log 2)) / Real.log 2 := by
      apply (le_div_iff₀ hlog).mpr
      linarith only [Real.log_two_lt_d9, Real.log_three_gt_d9]
    linarith only [hc]

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
