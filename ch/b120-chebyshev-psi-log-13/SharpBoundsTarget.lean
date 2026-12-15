import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Chebyshev Second Function ψ(13) = log(lcm(1..13)) ≥ C (≈ 12.7949) (Exact Chebyshev ψ(13) ≈ 12.79486). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ Real.log (((Finset.Icc 1 13).lcm id : ℕ) : ℝ)

theorem target_bound : target_pred (12794/1000) := by
  have h : (Finset.Icc (1 : ℕ) 13).lcm id = 360360 := rfl
  have hc : (((Finset.Icc (1 : ℕ) 13).lcm id : ℕ) : ℝ) = 360360 := by norm_num [h]
  unfold target_pred
  rw [hc]
  have hlog360360 : Real.log 360360 = (18:ℝ)*Real.log 2 + Real.log (45045/32768:ℝ) := by
    calc Real.log 360360 = Real.log ((2:ℝ)^18 * (45045/32768:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo360360 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (12277/77813:ℝ) by norm_num) (by norm_num : (12277/77813:ℝ) < 1) 4
  rw [show (1+(12277/77813:ℝ))/(1-(12277/77813:ℝ)) = (45045/32768:ℝ) by norm_num] at hlo360360
  norm_num [Finset.sum_range_succ] at hlo360360
  rw [hlog360360]
  linarith only [Real.log_two_gt_d9, hlo360360]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
