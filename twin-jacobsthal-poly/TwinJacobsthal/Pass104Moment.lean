import TwinJacobsthal.Pass104Discrepancy
import TwinJacobsthal.Pass104Formula
open Goldbach Goldbach.ArithmeticSupports Set MeasureTheory
namespace TwinJacobsthal.Pass104
noncomputable section
-- The logarithmic primitive is taken from Goldbach.LogQuadraticIntegral.
private def logPowerKernel (L : ℝ) (k : ℕ) (t : ℝ) : ℝ := (L-Real.log t)^k

private def logPowerDerivative (L : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  -(k : ℝ)*(L-Real.log t)^(k-1)/t

private theorem hasDerivAt_logPowerKernel (L : ℝ) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (logPowerKernel L k) (logPowerDerivative L k t) t := by
  convert ((Real.hasDerivAt_log (ne_of_gt ht)).const_sub L).pow k using 1
  unfold logPowerDerivative
  ring

private theorem continuousOn_logPowerDerivative (L : ℝ) (k : ℕ) {z U : ℝ} (hz : 0 < z) :
    ContinuousOn (logPowerDerivative L k) (Icc z U) := by
  have ht0 : ∀ t ∈ Icc z U, 0 < t := fun t ht => hz.trans_le ht.1
  have hl := continuousOn_id.log (fun t ht => ne_of_gt (ht0 t ht))
  exact (continuousOn_const.mul ((continuousOn_const.sub hl).pow (k-1))).div continuousOn_id
    (fun t ht => ne_of_gt (ht0 t ht))

private theorem logPowerKernel_nonneg {L t : ℝ} (hL : Real.log t ≤ L) (k : ℕ) :
    0 ≤ logPowerKernel L k t := pow_nonneg (sub_nonneg.mpr hL) k

private theorem logPowerDerivative_nonpos {L t : ℝ} (ht : 0 < t) (hL : Real.log t ≤ L) (k : ℕ) :
    logPowerDerivative L k t ≤ 0 := by
  apply div_nonpos_of_nonpos_of_nonneg _ ht.le
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg k))
    (pow_nonneg (sub_nonneg.mpr hL) (k-1))

private def logQuadraticKernel (a b c L t : ℝ) : ℝ :=
  a*(L-Real.log t)^2+b*(L-Real.log t)+c

private def logQuadraticPrimitive (a b c L t : ℝ) : ℝ :=
  2*((a*L^2+b*L+c)*Real.log (Real.log t)-
    (2*a*L+b)*Real.log t+a/2*(Real.log t)^2)

private theorem hasDerivAt_logQuadraticPrimitive (a b c L : ℝ) {t : ℝ} (ht : 1 < t) :
    HasDerivAt (logQuadraticPrimitive a b c L)
      (logQuadraticKernel a b c L t*(2/(t*Real.log t))) t := by
  have ht0 : t ≠ 0 := ne_of_gt (by linarith : 0 < t)
  have hl0 : Real.log t ≠ 0 := ne_of_gt (Real.log_pos ht)
  have hd := Real.hasDerivAt_log ht0
  convert ((((hd.log hl0).const_mul (a*L^2+b*L+c)).sub
    (hd.const_mul (2*a*L+b))).add ((hd.pow 2).const_mul (a/2))).const_mul 2 using 1
  unfold logQuadraticKernel
  field_simp
  ring

private theorem continuousOn_logQuadraticKernel (a b c L : ℝ) {q U : ℝ} (hq : 0 < q) :
    ContinuousOn (logQuadraticKernel a b c L) (Icc q U) := by
  have hl : ContinuousOn Real.log (Icc q U) :=
    continuousOn_id.log (fun t ht => ne_of_gt (hq.trans_le ht.1))
  exact ((continuousOn_const.mul ((continuousOn_const.sub hl).pow 2)).add
    (continuousOn_const.mul (continuousOn_const.sub hl))).add continuousOn_const

private theorem continuousOn_jWindowDensity {z U : ℝ} (hz : 1 < z) :
    ContinuousOn (fun t : ℝ => 2/(t*Real.log t)) (Icc z U) := by
  have ht0 : ∀ t ∈ Icc z U, 0 < t := fun t ht => lt_trans (by norm_num) (hz.trans_le ht.1)
  have hl := continuousOn_id.log (fun t ht => ne_of_gt (ht0 t ht))
  exact continuousOn_const.div (continuousOn_id.mul hl)
    (fun t ht => mul_ne_zero (ne_of_gt (ht0 t ht)) (ne_of_gt (Real.log_pos (hz.trans_le ht.1))))


private theorem integral_logQuadraticKernel {q U : ℝ} (hq : 1 < q) (hU : q ≤ U)
    (a b c L : ℝ) :
    (∫ t in q..U, logQuadraticKernel a b c L t*(2/(t*Real.log t))) =
      logQuadraticPrimitive a b c L U-logQuadraticPrimitive a b c L q := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t ht
    rw [uIcc_of_le hU] at ht
    exact hasDerivAt_logQuadraticPrimitive a b c L (hq.trans_le ht.1)
  · exact (((continuousOn_logQuadraticKernel a b c L (by linarith)).mul
      (continuousOn_jWindowDensity hq)).mono (by rw [uIcc_of_le hU])).intervalIntegrable

private def logQuadraticMoment (a b c L X : ℝ) : ℝ :=
  a*L^2*(2*X^2*Real.log X-3*X^2+4*X-1)+
    b*L*(2*X*Real.log X-2*X+2)+2*c*Real.log X

private theorem integral_logQuadraticKernel_rpow {q X : ℝ} (hq : 1 < q) (hX : 1 ≤ X)
    (a b c : ℝ) :
    (∫ t in q..q^X, logQuadraticKernel a b c (Real.log (q^X)) t*(2/(t*Real.log t))) =
      logQuadraticMoment a b c (Real.log q) X := by
  have hq0 : 0 < q := by linarith
  have hX0 : X ≠ 0 := ne_of_gt (by linarith : 0 < X)
  have hl0 : Real.log q ≠ 0 := ne_of_gt (Real.log_pos hq)
  have hqX : q ≤ q^X := by
    calc q = q^(1 : ℝ) := (Real.rpow_one q).symm
         _ ≤ q^X := Real.rpow_le_rpow_of_exponent_le hq.le hX
  rw [integral_logQuadraticKernel hq hqX]
  simp only [logQuadraticPrimitive, Real.log_rpow hq0, Real.log_mul hX0 hl0,
    logQuadraticMoment]
  ring

theorem first_moment_error_general {q X : ℝ} (hq : Real.exp 6000≤q) (hx : 1≤X) :
    |weightedJWindow q (q^X) (fun t => (Real.log (q^X)-Real.log t)^2)
     -(Real.log q)^2*momentShape X| ≤ (557/1000000)*((X-1)*Real.log q)^2 := by
  have hq1 : 1<q := by linarith [Real.add_one_le_exp (6000:ℝ)]
  have hcut : q≤q^X := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hq1.le hx
  let L := Real.log (q^X)
  have H := weightedJWindow_error_of_discrepancy hq1 hcut
    (f:=logPowerKernel L 2) (f':=logPowerDerivative L 2)
    (fun t ht => hasDerivAt_logPowerKernel L 2 (by linarith [ht.1]))
    (continuousOn_logPowerDerivative L 2 (by linarith))
    (by dsimp [logPowerKernel]; positivity)
    (fun t ht => logPowerDerivative_nonpos (by linarith [ht.1]) (Real.log_le_log (by linarith [ht.1]) ht.2) 2)
    (fun t ht => mass_error hq ht.1)
  have he := integral_logQuadraticKernel_rpow hq1 hx 1 0 0
  simp only [logQuadraticKernel,one_mul,mul_zero,zero_mul,add_zero,logQuadraticMoment] at he
  dsimp [L,logPowerKernel] at H
  rw [he] at H
  change |_- (Real.log q)^2*momentShape X| ≤ _ at H
  rw [show (Real.log (q^X)-Real.log q)^2=((X-1)*Real.log q)^2 by rw [Real.log_rpow (by linarith : 0<q)]; ring] at H
  exact H

theorem first_moment_error {q X : ℝ} (hq : Real.exp 6000≤q) (hx : 1≤X) (hu : X≤2) :
    |weightedJWindow q (q^X) (fun t => (Real.log (q^X)-Real.log t)^2)
     -(Real.log q)^2*momentShape X| ≤ (557/1000000)*(Real.log q)^2 := by
  have H := first_moment_error_general hq hx
  apply H.trans (mul_le_mul_of_nonneg_left _ (by norm_num))
  have hq1 : 1<q := by linarith [Real.add_one_le_exp (6000:ℝ)]
  have hl := (Real.log_pos hq1).le
  apply pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hx) hl) _ 2
  linarith only [mul_le_mul_of_nonneg_right hu hl]

theorem first_mass_le {q X : ℝ} (hq : Real.exp 6000≤q) (hx : 1≤X) (hu : X≤2) :
    firstMass (primeJWindow q (q^X)) LogDP.jWeight ≤ 7/5 := by
  have hq1 : 1<q := by linarith [Real.add_one_le_exp (6000:ℝ)]
  have hcut : q≤q^X := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hq1.le hx
  have h := (abs_le.mp (mass_error hq hcut)).2
  rw [jWindowModel,Real.log_rpow (by linarith : 0<q),Real.log_mul (by linarith) (Real.log_pos hq1).ne'] at h
  have := Real.log_le_log (by linarith : 0<X) hu
  linarith [Real.log_two_lt_d9]

end
end TwinJacobsthal.Pass104
