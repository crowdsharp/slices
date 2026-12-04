import JacobsthalFormal.DiskDerivativeExtendedV224
set_option autoImplicit false
namespace JacobsthalFormal
open Set Metric
noncomputable section

theorem zetaReflectedFunction_logDerivative_bound_extended (t : ℝ) {z : ℂ}
    (hz : z ∈ closedBall ((2:ℂ)+Complex.I*t) (9/8)) :
    ‖deriv (zetaReflectedFunction ((2:ℂ)+Complex.I*t)) z/
      zetaReflectedFunction ((2:ℂ)+Complex.I*t) z‖ ≤
      1216*Real.log (2*(1+3*(|t|+3)*(|t|+4))) := by
  let c : ℂ := (2:ℂ)+Complex.I*t
  let B : ℝ := Real.log (2*(1+3*(|t|+3)*(|t|+4)))
  have hB : 0 < B := zetaLocalLogScale_pos t
  obtain ⟨P, hPc, hP, hPd, he⟩ := zetaReflectedFunction_exists_log c
  have hRe : ∀ w ∈ ball c (5/4), (P w).re < 2*B := by
    intro w hw
    have hwc : w ∈ closedBall c (5/4) := ball_subset_closedBall hw
    have hwR : w ∈ closedBall c (3/2) :=
      closedBall_subset_closedBall (by norm_num) hwc
    have h := normalized_disk_log_re_le (by norm_num : (0:ℝ)<1/2)
      (zetaReflectedFunction_center_lower t) (zetaReflectedFunction_disk_upper t hwR)
      (zetaReflectedFunction_ne_zero hwc) (he w hw)
    have heq : (1+3*(|t|+3)*(|t|+4))/(1/2:ℝ) =
        2*(1+3*(|t|+3)*(|t|+4)) := by ring
    rw [heq] at h
    change (P w).re ≤ B at h
    linarith
  have hbound := disk_realPart_deriv_bound_extended (by positivity : 0 < 2*B) hP hPc hRe hz
  have hzin : z ∈ ball c (5/4) := closedBall_subset_ball (by norm_num) hz
  rw [(hPd z hzin).deriv] at hbound
  change _ ≤ 1216*B
  nlinarith


end
end JacobsthalFormal
