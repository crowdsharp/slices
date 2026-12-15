import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Chebyshev Second Function ψ(10) = log(lcm(1..10)) ≥ C (≈ 7.8320) (Exact Chebyshev ψ(10) ≈ 7.83201). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ Real.log (((Finset.Icc 1 10).lcm id : ℕ) : ℝ)

theorem target_bound : target_pred (979/125) := by
  have h : (Finset.Icc (1 : ℕ) 10).lcm id = 2520 := rfl
  have hc : (((Finset.Icc (1 : ℕ) 10).lcm id : ℕ) : ℝ) = 2520 := by norm_num [h]
  unfold target_pred
  rw [hc]
  have hlog2520 : Real.log 2520 = (11:ℝ)*Real.log 2 + Real.log (315/256:ℝ) := by
    calc Real.log 2520 = Real.log ((2:ℝ)^11 * (315/256:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo2520 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (59/571:ℝ) by norm_num) (by norm_num : (59/571:ℝ) < 1) 4
  rw [show (1+(59/571:ℝ))/(1-(59/571:ℝ)) = (315/256:ℝ) by norm_num] at hlo2520
  norm_num [Finset.sum_range_succ] at hlo2520
  rw [hlog2520]
  linarith only [Real.log_two_gt_d9, hlo2520]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
