import JacobsthalFormal.ZetaReflectedFunctionV224

/-! Exact local zero contributions to the actual zeta logarithmic derivative.
The reflected correction has a logarithmic bound; a quantitative bound on
H'/H remains a separate analytic obligation. -/
set_option autoImplicit false
namespace JacobsthalFormal
open Set Metric Filter
open scoped BigOperators Topology ComplexConjugate
noncomputable section

private theorem local_zero_geometry (c : ℂ) :
    ∀ a ∈ zetaDiskZeros c (5/4), ‖a-c‖ ≤ 5/4 :=
  fun a ha => mem_closedBall_iff_norm.mp ((mem_zetaDiskZeros c a (5/4)).mp ha).1

/-- The reflected function has the quotient's logarithmic derivative minus
an explicit finite reflected correction. -/
theorem zetaReflectedFunction_logDerivative {c z : ℂ}
    (hz : z ∈ closedBall c (5/4)) :
    deriv (zetaReflectedFunction c) z/zetaReflectedFunction c z =
      deriv (zetaZeroQuotient c) z/zetaZeroQuotient c z -
        reflectedZeroCorrection (zetaDiskZeros c (5/4)) zetaZeroMultiplicity c z := by
  have hzR : z ∈ closedBall c (3/2) :=
    closedBall_subset_closedBall (by norm_num) hz
  change deriv (fun w => zetaZeroQuotient c w*zetaReflectedProduct c w) z /
    (zetaZeroQuotient c z*zetaReflectedProduct c z) = _
  rw [logDerivative_mul ((zetaZeroQuotient_spec c).1 z)
    (zetaReflectedProduct_differentiable c z) ((zetaZeroQuotient_spec c).2.1 z hz)
    (zetaReflectedProduct_ne_zero hzR)]
  have h := reflectedProduct_logDerivative (zetaDiskZeros c (5/4)) zetaZeroMultiplicity
    (local_zero_geometry c) (mem_closedBall_iff_norm.mp hzR)
  change deriv (zetaReflectedProduct c) z/zetaReflectedProduct c z = _ at h
  rw [h, sub_eq_add_neg]

/-- Exact finite zero expansion for G'/G at every nonzero point in the inner disk. -/
theorem zetaPoleRemoved_local_logDerivative {c z : ℂ}
    (hz : z ∈ closedBall c (5/4)) (hn : zetaPoleRemoved z ≠ 0) :
    deriv zetaPoleRemoved z/zetaPoleRemoved z =
      (∑ a ∈ zetaDiskZeros c (5/4), (zetaZeroMultiplicity a:ℂ)/(z-a)) +
      deriv (zetaReflectedFunction c) z/zetaReflectedFunction c z +
      reflectedZeroCorrection (zetaDiskZeros c (5/4)) zetaZeroMultiplicity c z := by
  have hza : ∀ a ∈ zetaDiskZeros c (5/4), z ≠ a := by
    intro a ha hza
    subst a
    exact hn ((zetaPoleRemoved_zero_iff z).mpr ((mem_zetaDiskZeros c z (5/4)).mp ha).2)
  have h := logDerivative_of_finite_factor (zetaDiskZeros c (5/4)) zetaZeroMultiplicity
    (zetaZeroQuotient_spec c).1 (zetaZeroQuotient_spec c).2.2 hza
    ((zetaZeroQuotient_spec c).2.1 z hz)
  rw [h, zetaReflectedFunction_logDerivative hz]
  ring

/-- Pole removal changes the logarithmic derivative by exactly 1/(z-1). -/
theorem zetaPoleRemoved_logDerivative {z : ℂ} (hz : z ≠ 1) (hn : riemannZeta z ≠ 0) :
    deriv zetaPoleRemoved z/zetaPoleRemoved z =
      1/(z-1)+deriv riemannZeta z/riemannZeta z := by
  have he : zetaPoleRemoved =ᶠ[𝓝 z] (fun w => (w-1)*riemannZeta w) := by
    filter_upwards [show ∀ᶠ w in 𝓝 z, w ≠ 1 from isOpen_ne.mem_nhds hz] with w hw
    exact Function.update_of_ne hw _ _
  rw [he.deriv_eq, he.eq_of_nhds]
  have h := logDerivative_mul (differentiableAt_id.sub_const 1)
    (differentiableAt_riemannZeta hz) (sub_ne_zero.mpr hz) hn
  simpa only [id_eq, deriv_sub_const, deriv_id''] using h

/-- The analytic term remaining after the pole and all inner zero contributions
are separated from the negative logarithmic derivative. -/
def zetaLocalAnalyticRemainder (c z : ℂ) : ℂ :=
  -deriv (zetaReflectedFunction c) z/zetaReflectedFunction c z -
    reflectedZeroCorrection (zetaDiskZeros c (5/4)) zetaZeroMultiplicity c z

/-- The actual zeta logarithmic derivative has this exact local expansion. -/
theorem zetaNegativeLogDerivative_local_expansion {c z : ℂ}
    (hz : z ∈ closedBall c (5/4)) (hp : z ≠ 1) (hn : riemannZeta z ≠ 0) :
    zetaNegativeLogDerivative z = 1/(z-1) -
      (∑ a ∈ zetaDiskZeros c (5/4), (zetaZeroMultiplicity a:ℂ)/(z-a)) +
      zetaLocalAnalyticRemainder c z := by
  have hgn : zetaPoleRemoved z ≠ 0 := by
    rw [zetaPoleRemoved, Function.update_of_ne hp]
    exact mul_ne_zero (sub_ne_zero.mpr hp) hn
  have he : zetaNegativeLogDerivative z =
      1/(z-1)-deriv zetaPoleRemoved z/zetaPoleRemoved z := by
    rw [zetaPoleRemoved_logDerivative hp hn]
    unfold zetaNegativeLogDerivative
    ring
  rw [he, zetaPoleRemoved_local_logDerivative hz hgn]
  unfold zetaLocalAnalyticRemainder
  ring

/-- The finite reflected correction is analytic in a neighborhood of every
point of the entire inner closed disk. -/
theorem zetaReflectedCorrection_analyticOnNhd (c : ℂ) :
    AnalyticOnNhd ℂ
      (reflectedZeroCorrection (zetaDiskZeros c (5/4)) zetaZeroMultiplicity c)
      (closedBall c (5/4)) := by
  intro z hz
  apply Finset.analyticAt_sum
  intro a ha
  have hzR : ‖z-c‖ ≤ 3/2 :=
    (mem_closedBall_iff_norm.mp hz).trans (by norm_num)
  have hd : reflectedZeroDenominator c a z ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ)<3/8)
      (reflectedZeroDenominator_lower (local_zero_geometry c a ha) hzR))
  exact analyticAt_const.mul (analyticAt_const.div
    (analyticAt_const.sub (analyticAt_const.mul (analyticAt_id.sub analyticAt_const))) hd)

/-- The remainder is analytic even at removed zeros and at the original pole. -/
theorem zetaLocalAnalyticRemainder_analyticOnNhd (c : ℂ) :
    AnalyticOnNhd ℂ (zetaLocalAnalyticRemainder c) (closedBall c (5/4)) := by
  have hh : AnalyticOnNhd ℂ (zetaReflectedFunction c) univ :=
    fun z _ => (zetaReflectedFunction_differentiable c).analyticAt z
  intro z hz
  exact ((hh.deriv z (mem_univ z)).neg.div (hh z (mem_univ z))
    (zetaReflectedFunction_ne_zero hz)).sub (zetaReflectedCorrection_analyticOnNhd c z hz)

/-- The finite reflected correction is O(log M(t)) with an explicit coefficient. -/
theorem zetaReflectedCorrection_log_bound (t : ℝ) {z : ℂ}
    (hz : z ∈ closedBall ((2:ℂ)+Complex.I*t) 1) :
    ‖reflectedZeroCorrection (zetaDiskZeros ((2:ℂ)+Complex.I*t) (5/4))
      zetaZeroMultiplicity ((2:ℂ)+Complex.I*t) z‖ ≤
      (5/4:ℝ)*(Real.log (2*(1+3*(|t|+3)*(|t|+4)))/Real.log (6/5)) := by
  have h := reflectedZeroCorrection_norm_le
    (zetaDiskZeros ((2:ℂ)+Complex.I*t) (5/4)) zetaZeroMultiplicity
    (local_zero_geometry _) (mem_closedBall_iff_norm.mp hz)
  exact h.trans (mul_le_mul_of_nonneg_left (zetaDiskZeroCount_le t) (by norm_num))

/-- The local remainder is quantitatively reduced to the single zero-free
logarithmic derivative H'/H. No bound on that term is assumed here. -/
theorem zetaLocalAnalyticRemainder_norm_reduction (t : ℝ) {z : ℂ}
    (hz : z ∈ closedBall ((2:ℂ)+Complex.I*t) 1) :
    ‖zetaLocalAnalyticRemainder ((2:ℂ)+Complex.I*t) z‖ ≤
      ‖deriv (zetaReflectedFunction ((2:ℂ)+Complex.I*t)) z/
        zetaReflectedFunction ((2:ℂ)+Complex.I*t) z‖ +
      (5/4:ℝ)*(Real.log (2*(1+3*(|t|+3)*(|t|+4)))/Real.log (6/5)) := by
  have h := norm_sub_le
    (-deriv (zetaReflectedFunction ((2:ℂ)+Complex.I*t)) z/
      zetaReflectedFunction ((2:ℂ)+Complex.I*t) z)
    (reflectedZeroCorrection (zetaDiskZeros ((2:ℂ)+Complex.I*t) (5/4))
      zetaZeroMultiplicity ((2:ℂ)+Complex.I*t) z)
  simp only [neg_div, norm_neg] at h
  simpa only [zetaLocalAnalyticRemainder, neg_div] using
    h.trans (add_le_add_left (zetaReflectedCorrection_log_bound t hz) _)

end
end JacobsthalFormal
