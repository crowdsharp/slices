import TwinJacobsthal.GMassNumericalCertificates
import TwinJacobsthal.GLogCoefficientNumerics
import TwinJacobsthal.T6ConstantNumerics
import TwinJacobsthal.ContourPolynomialAsymptotics
import TwinJacobsthal.Pass101Signed

namespace TwinJacobsthal.Pass103
open Goldbach.ArithmeticSupports
noncomputable section

theorem coarse_G_error {x : ℝ} (hx : 1≤x) :
    |G2 x-G2MainPolynomial x| ≤ 170 := by
  have hg := sixWheelEulerConstant_enclosure_pass34
  have ht := T6EulerConstant_enclosure
  have hm : gContourWeightedMass ≤ 204/25 := by linarith [gContourWeightedMass_partial_upper,gMassPartialProduct_4096_upper]
  have h : 44/3+contourLogPolynomialMajorant (1/18) (2*sixWheelEulerConstant/3) T6EulerConstant ≤ 104/5 := by
    unfold contourLogPolynomialMajorant
    rw [abs_of_nonneg (by norm_num : (0:ℝ)≤1/18), abs_of_nonneg (by linarith : 0≤2*sixWheelEulerConstant/3),
      abs_of_nonneg (by linarith : 0≤T6EulerConstant)]
    linarith
  have hK := mul_le_mul h hm gContourWeightedMass_nonneg (by norm_num)
  change gContourAsymptoticConstant ≤ _ at hK
  have h1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num : (-(1/4):ℝ)≤0)
  exact (G2_polynomial_error (by linarith)).trans ((mul_le_of_le_one_right gContourAsymptoticConstant_nonneg h1).trans (by linarith))

theorem polynomial_J0 {W : ℝ} (hW : 1≤W) :
    (6311/100000)*(Real.log W)^2-340 ≤ J0Inclusive W ∧
    J0Inclusive W ≤ (6312/100000)*(Real.log W)^2+(65/100)*Real.log W+341 := by
  have h0 := coarse_G_error (x:=1) le_rfl
  rw [show G2 1=0 from contourSum_eq_zero_of_le_one _ le_rfl] at h0
  simp only [G2MainPolynomial,Real.log_one,zero_pow (by decide : 2≠0),mul_zero,zero_add,zero_sub,abs_neg] at h0
  let T : ℝ := (⌊W⌋₊:ℝ)+1
  have hT : W≤T := (Nat.lt_floor_add_one W).le
  have hTW : T ≤ 2*W := by dsimp [T]; linarith [Nat.floor_le (by linarith : 0≤W)]
  have hL := Real.log_le_log (by linarith : 0<W) hT
  have hU := Real.log_le_log (by linarith : 0<T) hTW
  rw [Real.log_mul (by norm_num) (by linarith)] at hU
  have hW0 := Real.log_nonneg hW
  have hT0 := hW0.trans hL
  have hT1 : Real.log T ≤ Real.log W+1 := by linarith [Real.log_two_lt_d9]
  have hs1 := pow_le_pow_left₀ hW0 hL 2
  have hs2 := pow_le_pow_left₀ hT0 hT1 2
  have A := gContourLeadingCoefficient_enclosure
  have B := gContourLogCoefficient_enclosure
  have H := abs_le.mp (coarse_G_error (hW.trans hT))
  rw [J0Inclusive_eq_G2_floor_succ (by linarith : 0≤W)]
  change _ ≤ G2 T ∧ G2 T ≤ _
  unfold G2MainPolynomial at H
  have la := mul_le_mul_of_nonneg_right A.1 (sq_nonneg (Real.log T))
  have ua := mul_le_mul_of_nonneg_right A.2 (sq_nonneg (Real.log T))
  have lb := mul_le_mul_of_nonneg_right B.1 hT0
  have ub := mul_le_mul_of_nonneg_right B.2 hT0
  constructor <;> linarith only [H.1,H.2,la,ua,lb,ub,(abs_le.mp h0).1,(abs_le.mp h0).2,
    hs1,hs2,hT0,hT1,hW0,sq_nonneg (Real.log W)]

end
end TwinJacobsthal.Pass103
