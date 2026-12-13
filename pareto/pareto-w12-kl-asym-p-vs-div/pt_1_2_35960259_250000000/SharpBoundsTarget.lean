import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Probability p vs. Asymmetric KL D_KL(p ‖ 1/4) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  0.5 ≤ x ∧ 0 < y ∧ ∃ k ∈ ({16, 24, 28} : Finset ℕ), ((k : ℝ) / 32) ≤ x ∧ y ≤ ((k : ℝ) / 32) * Real.log (4 * ((k : ℝ) / 32)) + (1 - (k : ℝ) / 32) * Real.log ((4 / 3 : ℝ) * (1 - (k : ℝ) / 32))

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto

private noncomputable def expansion (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range 10, t ^ (2 * i + 1) / (2 * (i : ℝ) + 1)

private theorem logLower (z t L : ℝ) (j : ℕ) (ht : 0 ≤ t) (ht' : t < 1)
    (hz : (2 : ℝ)^j * ((1+t)/(1-t)) = z)
    (hn : L ≤ j * (0.6931471803 : ℝ) + 2 * expansion t) :
    L ≤ Real.log z := by
  rw [← hz, Real.log_mul (by positivity) (div_pos (by linarith) (by linarith)).ne',
    Real.log_pow]
  have h := Real.sum_range_le_log_div ht ht' 10
  push_cast at h
  have hj := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) j)
  unfold expansion at hn
  linarith only [h, hj, hn]

private theorem logUpper (z t U : ℝ) (j : ℕ) (ht : 0 ≤ t) (ht' : t < 1)
    (hz : (2 : ℝ)^j * ((1+t)/(1-t)) = z)
    (hn : j * (0.6931471808 : ℝ) + 2 * (expansion t + t^21/(1-t^2)) ≤ U) :
    Real.log z ≤ U := by
  rw [← hz, Real.log_mul (by positivity) (div_pos (by linarith) (by linarith)).ne',
    Real.log_pow]
  have h := Real.log_div_le_sum_range_add ht ht' 10
  push_cast at h
  norm_num at h
  have hj := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) j)
  unfold expansion at hn
  linarith only [h, hj, hn]

private theorem logA : (6931471803/10000000000 : ℝ) ≤ Real.log (2/1 : ℝ) := by
  apply logLower _ (0/1 : ℝ) _ 1
  all_goals norm_num [expansion, Finset.sum_range_succ]

private theorem logB : (-2027325541/5000000000 : ℝ) ≤ Real.log (2/3 : ℝ) := by
  have h : Real.log (3/2 : ℝ) ≤ (2027325541/5000000000 : ℝ) := by
    apply logUpper _ (1/5 : ℝ) _ 0
    all_goals norm_num [expansion, Finset.sum_range_succ]
  rw [show (2/3 : ℝ) = ((3/2 : ℝ))⁻¹ by norm_num, Real.log_inv]
  linarith only [h]

private theorem klLower :
    (35960259/250000000 : ℝ) ≤ ((16 : ℝ) / 32) * Real.log (4 * ((16 : ℝ) / 32)) +
        (1 - (16 : ℝ) / 32) * Real.log ((4 / 3 : ℝ) * (1 - (16 : ℝ) / 32)) := by
  rw [show (4 : ℝ) * ((16 : ℝ) / 32) = (2/1 : ℝ) by norm_num,
    show (4 / 3 : ℝ) * (1 - (16 : ℝ) / 32) = (2/3 : ℝ) by norm_num]
  linarith only [logA, logB]

theorem target_point : pareto_pred (1 / 2 : ℝ) (35960259/250000000 : ℝ) := by
  refine ⟨by norm_num, by norm_num, 16, by simp, by norm_num, ?_⟩
  exact klLower

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
