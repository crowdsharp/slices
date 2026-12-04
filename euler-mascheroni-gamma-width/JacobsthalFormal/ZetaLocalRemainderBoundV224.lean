import JacobsthalFormal.DiskCaratheodoryV224

/-! A quantitative local zero expansion for the actual zeta function.
All analytic estimates here are derived from the reflected entire function,
its disk bounds, and the normalized logarithm construction. -/
set_option autoImplicit false
namespace JacobsthalFormal
open Set Metric
open scoped BigOperators Topology NNReal
noncomputable section

/-- The actual reflected zeta function admits a normalized logarithm on the
zero-removal disk, with its actual logarithmic derivative. -/
theorem zetaReflectedFunction_exists_log (c : ℂ) :
    ∃ P : ℂ → ℂ, P c = 0 ∧ DifferentiableOn ℂ P (ball c (5/4)) ∧
      (∀ z ∈ ball c (5/4), HasDerivAt P
        (deriv (zetaReflectedFunction c) z/zetaReflectedFunction c z) z) ∧
      ∀ z ∈ ball c (5/4), Complex.exp (P z) =
        zetaReflectedFunction c z/zetaReflectedFunction c c := by
  exact exists_normalized_disk_log (R := (5/4:ℝ≥0)) (by norm_num)
    (fun z _ => (zetaReflectedFunction_differentiable c).analyticAt z)
    (fun _ hz => zetaReflectedFunction_ne_zero hz)

/-- The logarithmic scale used in the local bounds is strictly positive at every height. -/
theorem zetaLocalLogScale_pos (t : ℝ) :
    0 < Real.log (2*(1+3*(|t|+3)*(|t|+4))) := by
  apply Real.log_pos
  have hp : 0 ≤ 3*(|t|+3)*(|t|+4) := by positivity
  linarith

/-- The missing zero-free logarithmic derivative term has an explicit logarithmic bound. -/
theorem zetaReflectedFunction_logDerivative_bound (t : ℝ) {z : ℂ}
    (hz : z ∈ closedBall ((2:ℂ)+Complex.I*t) 1) :
    ‖deriv (zetaReflectedFunction ((2:ℂ)+Complex.I*t)) z/
      zetaReflectedFunction ((2:ℂ)+Complex.I*t) z‖ ≤
      288*Real.log (2*(1+3*(|t|+3)*(|t|+4))) := by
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
  have hbound := disk_realPart_deriv_bound (by positivity : 0 < 2*B) hP hPc hRe hz
  have hzin : z ∈ ball c (5/4) := closedBall_subset_ball (by norm_num) hz
  rw [(hPd z hzin).deriv] at hbound
  change _ ≤ 288*B
  nlinarith

/-- The complete analytic remainder is logarithmically bounded on the unit disk.
The coefficient is explicit; no quantitative zero-free strip is a hypothesis. -/
theorem zetaLocalAnalyticRemainder_log_bound (t : ℝ) {z : ℂ}
    (hz : z ∈ closedBall ((2:ℂ)+Complex.I*t) 1) :
    ‖zetaLocalAnalyticRemainder ((2:ℂ)+Complex.I*t) z‖ ≤
      (288+(5/4:ℝ)/Real.log (6/5))*Real.log (2*(1+3*(|t|+3)*(|t|+4))) := by
  have h := (zetaLocalAnalyticRemainder_norm_reduction t hz).trans
    (add_le_add_right (zetaReflectedFunction_logDerivative_bound t hz) _)
  convert h using 1 <;> ring

/-- An explicit error estimate for the actual local zero expansion of -zeta'/zeta. -/
theorem zetaNegativeLogDerivative_local_error_bound (t : ℝ) {z : ℂ}
    (hz : z ∈ closedBall ((2:ℂ)+Complex.I*t) 1)
    (hp : z ≠ 1) (hn : riemannZeta z ≠ 0) :
    ‖zetaNegativeLogDerivative z - (1/(z-1) -
      ∑ a ∈ zetaDiskZeros ((2:ℂ)+Complex.I*t) (5/4),
        (zetaZeroMultiplicity a:ℂ)/(z-a))‖ ≤
      (288+(5/4:ℝ)/Real.log (6/5))*Real.log (2*(1+3*(|t|+3)*(|t|+4))) := by
  rw [zetaNegativeLogDerivative_local_expansion
    (closedBall_subset_closedBall (by norm_num) hz) hp hn, add_sub_cancel_left]
  exact zetaLocalAnalyticRemainder_log_bound t hz

/-- The real part of the expansion has a two-sided explicit error bound. -/
theorem zetaNegativeLogDerivative_local_real_error_bound (t : ℝ) {z : ℂ}
    (hz : z ∈ closedBall ((2:ℂ)+Complex.I*t) 1)
    (hp : z ≠ 1) (hn : riemannZeta z ≠ 0) :
    |(zetaNegativeLogDerivative z).re - (1/(z-1) -
      ∑ a ∈ zetaDiskZeros ((2:ℂ)+Complex.I*t) (5/4),
        (zetaZeroMultiplicity a:ℂ)/(z-a)).re| ≤
      (288+(5/4:ℝ)/Real.log (6/5))*Real.log (2*(1+3*(|t|+3)*(|t|+4))) := by
  have h := zetaNegativeLogDerivative_local_error_bound t hz hp hn
  exact (Complex.abs_re_le_abs _).trans h

end
end JacobsthalFormal
