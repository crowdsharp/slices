import Pass90H6Final
import Pass90AllStarts

namespace TwinBrunSieve.Certificate90
open Certificate53 Certificate69 Certificate70 Certificate73 Certificate74 Certificate75 Certificate76

open private log_ge_269_tenths from Pass74Shift

theorem printed_reserve {y : ℝ} (hy : 500000000000≤y) :
    printedDenominator y+700*y^(-(1/5:ℝ)) ≤ 48*twinConstant*kernelSum y := by
  have ha := a8_of_mass Certificate90H6.manuscript_mass_enclosure.2.le
  have hc := printed_denominator_le_expansion (e:=a8+700) hy (by linarith only [ha])
  have hy0 : 0 < y := by linarith
  have hQ := siftingCutoff_ge_one (show siftingScale ≤ y by unfold siftingScale; linarith)
  have h := mul_le_mul_of_nonneg_left (actual_abel_lower hQ)
    (show 0 ≤ 4/actualSieveA2 from div_nonneg (by norm_num) laurent_leading_coefficient_pos.le)
  rw [normalize_abel actualSieveA2 actualSieveA1 actualSieveA0 (linearKernelIntegral (111/100)) (linearKernelLogIntegral (111/100)) remainderFactor abelWeightMass (111/100) hy0 laurent_leading_coefficient_pos.ne' (by norm_num)] at h
  have hs : 4/actualSieveA2=48*twinConstant := by
    rw [actualSieveA2,laurent_leading_coefficient]; simp [div_eq_mul_inv] <;> ring
  conv_rhs at h => rw [hs]
  apply le_trans _ h
  change _ ≤ (Real.log y)^2+(2*abelLinear-2*Real.log siftingScale)*Real.log y +
    ((Real.log siftingScale)^2-2*abelLinear*Real.log siftingScale+4*abelConstant) - a8*y^(-(1/5:ℝ)) -
    ((4/(kernelMoment 0/2))*((2*(kernelMoment 0/2)+Certificate72.constantCoefficient)/(111/100))*
       Real.sqrt siftingScale)*y^(-(1/2:ℝ))
  unfold printedDenominator
  linarith only [hc]

theorem printed_origin_cost {y : ℝ} (hy : 500000000000≤y) :
    2*Real.sqrt y*(printedDenominator y*(printedDenominator y+700*y^(-(1/5:ℝ)))) <
      8*twinConstant*y*(700*y^(-(1/5:ℝ))) := by
  let l := Real.log y
  let D := printedDenominator y
  have hy0 : 0<y := by linarith
  have h1 : 1≤y := by linarith
  have hl : 24≤l := by dsimp [l]; linarith only [log_ge_269_tenths hy]
  have he : 6≤Real.exp (9/5:ℝ) := by
    apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤9/5) 9)
    simp_rw [Finset.sum_range_succ,Nat.factorial_succ]
    norm_num
  have hlin := Real.add_one_le_exp (3*l/40-9/5)
  have hfac : Real.exp (3*l/40)=Real.exp (9/5)*Real.exp (3*l/40-9/5) := by rw [← Real.exp_add]; ring_nf
  have he' := mul_le_mul_of_nonneg_right he (Real.exp_pos (3*l/40-9/5)).le
  have hlog : l≤4*Real.exp (3*l/40) := by linarith only [hfac,he',hlin,hl]
  have h4 := pow_le_pow_left₀ (by linarith only [hl]) hlog 4
  have hp : (Real.exp (3*l/40))^4=y^(3/10:ℝ) := by
    rw [← Real.exp_nat_mul,Real.rpow_def_of_pos hy0]
    congr 1
    dsimp [l]
    ring
  rw [mul_pow,hp] at h4
  have hp1 : y^(-(1/5:ℝ))≤1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
  have he0 := Real.rpow_nonneg hy0.le (-(1/5:ℝ))
  have hD : 0<D := printed_denominator_positive hy
  have hs : printedShift y ≤ 10 := by
    have hl' : 0≤Real.log y := Real.log_nonneg h1
    unfold printedShift
    have h : 0≤(530377/100000+(4920007/100)*y^(-(1/5:ℝ))+(9161/100)*y^(-(1/2:ℝ)))/Real.log y := by positivity
    linarith only [h]
  have hd : D≤(3/2)*l^2 := by
    have h := mul_le_mul_of_nonneg_left (add_le_add_left hs l) (show 0≤l by linarith)
    change D ≤ l*(l+10) at h
    nlinarith only [h,hl,sq_nonneg (l-24)]
  have hd' : D+700*y^(-(1/5:ℝ))≤3*l^2 := by nlinarith only [hd,hl,hp1,sq_nonneg (l-24)]
  have hm := mul_le_mul hd hd' (show 0≤D+700*y^(-(1/5:ℝ)) by linarith) (by positivity)
  have heq : Real.sqrt y*y^(3/10:ℝ)=y*y^(-(1/5:ℝ)) := by
    calc
      _ = y^((1/2:ℝ)+3/10) := by rw [Real.sqrt_eq_rpow,Real.rpow_add hy0]
      _ = y^(1:ℝ)*y^(-(1/5:ℝ)) := by rw [← Real.rpow_add hy0]; norm_num
      _ = _ := by rw [Real.rpow_one]
  have hb : D*(D+700*y^(-(1/5:ℝ))) ≤ 1152*y^(3/10:ℝ) := by nlinarith only [hm,h4]
  have hC := mul_lt_mul_of_pos_right (by linarith only [constant_lower] : (10:ℝ)<8*twinConstant)
    (mul_pos hy0 (Real.rpow_pos_of_pos hy0 (-(1/5:ℝ))))
  have ht := mul_le_mul_of_nonneg_left hb (show 0≤2*Real.sqrt y by positivity)
  change 2*Real.sqrt y*(D*(D+700*y^(-(1/5:ℝ)))) < _
  nlinarith only [heq,ht,hC,mul_pos hy0 (Real.rpow_pos_of_pos hy0 (-(1/5:ℝ)))]
end TwinBrunSieve.Certificate90
