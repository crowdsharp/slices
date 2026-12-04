import CoordinatorSmallTwins113
import V5Eta3602000
import Pass77Start

namespace TwinBrunSieve.Certificate114Counts
open Certificate72 Certificate73 Certificate74 Certificate76 Certificate111Quarter
open Certificate112V40 Certificate112Counts
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
set_option autoImplicit false

theorem eta_ratio_v44 : (81814396274:ℝ)/10^10 < etaRatio ∧
    etaRatio < (81814406876:ℝ)/10^10 := by
  have e2 := BrunTitchmarsh.selbergEta_mul_new_prime (M:=1) (p:=2) (by norm_num) (by decide) (by decide)
  have e3 := BrunTitchmarsh.selbergEta_mul_new_prime (M:=2) (p:=3) (by norm_num) (by decide) (by decide)
  norm_num at e2 e3
  rw [Certificate73.eta_identity]
  have h := JacobsthalFormal.V5Transfer.Eta3602000.primorial_shift_6
  constructor <;> linarith only [h.1,h.2,e2,e3]

theorem v44_scale_log_enclosure :
    (178932142 : ℝ)/10^8 ≤ Real.log v40Scale ∧
      Real.log v40Scale ≤ (178932143 : ℝ)/10^8 := by
  have h := rational_log_certificate
    (x:=14963473881/2500000000) (q:=14963473881/20000000000)
    (lo:=178932142/100000000) (hi:=178932143/100000000) 3 24
    (by norm_num) (by norm_num [abs_div]) (by norm_num)
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,
      rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,
      rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
  norm_num [v40Scale] at h ⊢
  exact h

/-- The exact-c linear denominator coefficient at the V40 cutoff. -/
theorem v44_linear_coefficient_reserve :
    (9753984 : ℝ)/10^6 + 43/10^8 ≤ 2*abelLinear-2*Real.log v40Scale := by
  have h := rational_log_certificate (x:=311/222) (q:=311/222)
    (lo:=337115530/1000000000) (hi:=337115531/1000000000) 0 24
    (by norm_num) (by norm_num [abs_div]) (by norm_num)
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,
      rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,
      rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
  unfold abelLinear
  rw [linearKernelIntegral_formula (by norm_num) (by norm_num)]
  norm_num at h ⊢
  linarith only [h.2, eta_ratio_v44.1,
    v44_scale_log_enclosure.2]

theorem v44_constant_coefficient_reserve :
    -(5300767 : ℝ)/10^6 + 85/10^8 ≤ (Real.log v40Scale)^2-
      2*abelLinear*Real.log v40Scale+4*abelConstant := by
  obtain ⟨il,iu⟩ := Certificate74.kernel_moment_enclosure
  obtain ⟨ll,lu⟩ := v44_scale_log_enclosure
  have en := eta_ratio_v44.2.le
  have i0 : 0 ≤ linearKernelIntegral (111/100) := le_trans (by norm_num) il
  have l0 : 0 ≤ Real.log v40Scale := le_trans (by norm_num) ll
  have eI := mul_le_mul en iu i0 (by norm_num)
  have k : abelLinear ≤ (81814406876 : ℝ)/10^10-2*(757562/10^6) := by
    unfold abelLinear
    linarith only [en,il]
  have kL := mul_le_mul k lu l0 (by norm_num)
  have l2 := pow_le_pow_left₀ (by norm_num) ll 2
  have hr : (8389113 : ℝ)/10^6 ≤
      Certificate72.constantCoefficient/(kernelMoment 0/2) := by
    simpa [actualSieveA0, actualSieveA2] using v40_constant_ratio_lower
  unfold abelConstant
  linarith only [eI,kL,l2,hr,Certificate74.log_moment_enclosure.2,
    mul_assoc (2 : ℝ) abelLinear (Real.log v40Scale)]

theorem v44_scale_eighth_upper : v40Scale^(1/8 : ℝ) ≤ (12506522162:ℝ)/10^10 := by
  apply le_of_pow_le_pow_left₀ (n:=8) (by decide) (by norm_num)
  rw [← Real.rpow_mul_natCast v40_scale_positive.le]
  norm_num [v40Scale]

/-- V44 quarter coefficient, using the retained certified twin constant interval. -/
theorem v44_quarter_coefficient_upper : quarterCoefficient ≤ (1628458:ℝ)/1000 := by
  have hC0 : 0 ≤ twinConstant := by linarith [Certificate89.manuscript_constant_interval.1]
  have hM0 := quarter_weight_mass_nonneg
  unfold quarterCoefficient
  calc
    _ ≤ 48*(132032366/10^8)*(408/25)*(1258919634/10^9)*(12506522162/10^10) := by
      gcongr
      · exact Real.rpow_nonneg v40_scale_positive.le _
      · exact Certificate89.manuscript_constant_interval.2.le
      · exact quarter_weight_mass_upper
      · exact v44_scale_eighth_upper
    _ ≤ (1628458:ℝ)/1000 := by norm_num

theorem v44_normalized_quarter_remainder {y : ℝ} (hy : v40Scale ≤ y) :
    48*twinConstant*|weightedFiveRoughJ (111/100) (v40Cutoff y)-
      weightedSieveMain (111/100) (v40Cutoff y)| ≤
      (1628458/1000)*y^(-(1/8 : ℝ)) := by
  have hy0 := v40_scale_positive.trans_le hy
  have hQ : 1 ≤ v40Cutoff y :=
    Real.one_le_rpow ((one_le_div v40_scale_positive).mpr hy) (by norm_num)
  have hC0 : 0 ≤ 48*twinConstant := by
    have := Certificate89.manuscript_constant_interval.1; positivity
  have h := mul_le_mul_of_nonneg_left (actual_weighted_quarter_error
    (by norm_num : (0:ℝ)<111/100) (by norm_num) hQ) hC0
  rw [v40_cutoff_quarter_power hy0] at h
  have he : 48*twinConstant*((408/25)*(v40Scale^(1/8:ℝ)*y^(-(1/8:ℝ)))*
      (linearWeight (111/100) 1+quarterErrorMoment (111/100))) =
      quarterCoefficient*y^(-(1/8:ℝ)) := by
    unfold quarterCoefficient quarterWeightMass
    ring
  rw [he] at h
  exact h.trans (mul_le_mul_of_nonneg_right v44_quarter_coefficient_upper (Real.rpow_nonneg hy0.le _))

theorem v44_linear_coefficient_lower : (9753984:ℝ)/10^6 ≤
    2*abelLinear-2*Real.log v40Scale := by linarith only [v44_linear_coefficient_reserve]
theorem v44_constant_coefficient_lower : -(5300767:ℝ)/10^6 ≤
    (Real.log v40Scale)^2-2*abelLinear*Real.log v40Scale+4*abelConstant := by
  linarith only [v44_constant_coefficient_reserve]

noncomputable def v44Denominator (y : ℝ) : ℝ :=
  (Real.log y)^2+(9753984/10^6)*Real.log y-5300767/10^6-
    min ((1628458/1000)*y^(-(1/8:ℝ))) ((4920007/100)*y^(-(1/5:ℝ)))-
    (458/5)*y^(-(1/2:ℝ))
noncomputable def v44Reserve (y : ℝ) : ℝ := (43/10^8)*Real.log y+85/10^8

theorem v44_combined_remainder {y : ℝ} (hy : v40Scale ≤ y) :
    48*twinConstant*|weightedFiveRoughJ (111/100) (v40Cutoff y)-
      weightedSieveMain (111/100) (v40Cutoff y)| ≤
      min ((1628458/1000)*y^(-(1/8:ℝ))) ((4920007/100)*y^(-(1/5:ℝ))) :=
  le_min (v44_normalized_quarter_remainder hy) (normalized_two_fifths_remainder hy)

theorem v44_main_lower {y : ℝ} (hy : v40Scale ≤ y) :
    (Real.log y)^2+(9753984/10^6)*Real.log y-5300767/10^6-
      (458/5)*y^(-(1/2:ℝ)) ≤
      48*twinConstant*weightedSieveMain (111/100) (v40Cutoff y) := by
  have hy0 := v40_scale_positive.trans_le hy
  have hl : 0 ≤ Real.log y := Real.log_nonneg
    ((by norm_num [v40Scale] : (1:ℝ) ≤ v40Scale).trans hy)
  have hb : 0 ≤ actualSieveA1 := le_trans (by norm_num) Certificate72.linear_coefficient_enclosure.1
  have hc : 0 ≤ actualSieveA0 := le_trans (by norm_num) Certificate72.constant_coefficient_enclosure.1
  have hp := polynomialAbelMain_lower (a:=actualSieveA2)
    (by norm_num : (0:ℝ)<111/100) (by norm_num) (v40_cutoff_ge_one hy)
    laurent_leading_coefficient_pos.le hb hc
  change _ ≤ polynomialAbelMain _ _ actualSieveA2 actualSieveA1 actualSieveA0 at hp
  rw [← weightedSieveMain_eq_polynomialAbelMain (v40_cutoff_ge_one hy)] at hp
  have h := mul_le_mul_of_nonneg_left hp
    (show 0 ≤ 4/actualSieveA2 from div_nonneg (by norm_num) laurent_leading_coefficient_pos.le)
  rw [v40_normalize_main actualSieveA2 actualSieveA1 actualSieveA0
    (linearKernelIntegral (111/100)) (linearKernelLogIntegral (111/100)) (111/100)
    hy0 laurent_leading_coefficient_pos.ne' (by norm_num)] at h
  conv_rhs at h => rw [normalization_factor]
  change (Real.log y)^2+(2*abelLinear-2*Real.log v40Scale)*Real.log y+
    ((Real.log v40Scale)^2-2*abelLinear*Real.log v40Scale+4*abelConstant)-
    ((4/actualSieveA2)*((2*actualSieveA2+actualSieveA0)/(111/100))*Real.sqrt v40Scale)*
      y^(-(1/2:ℝ)) ≤ _ at h
  have hlc := mul_le_mul_of_nonneg_right v44_linear_coefficient_lower hl
  have he := mul_le_mul_of_nonneg_right v40_endpoint_coefficient_upper
    (Real.rpow_nonneg hy0.le (-(1/2:ℝ)))
  linarith only [h,hlc,he,v44_constant_coefficient_lower]

/-- The combined V40 denominator is below the actual weighted sieve sum.
No finite table or additional analytic estimate is assumed. -/
theorem v44_denominator_le_actual {y : ℝ} (hy : v40Scale ≤ y) :
    v44Denominator y ≤ 48*twinConstant*weightedFiveRoughJ (111/100) (v40Cutoff y) := by
  have he := v44_combined_remainder hy
  have hm := v44_main_lower hy
  have hC0 : 0 ≤ 48*twinConstant := by
    have := Certificate89.manuscript_constant_interval.1; positivity
  have hl := mul_le_mul_of_nonneg_left
    (neg_abs_le (weightedFiveRoughJ (111/100) (v40Cutoff y)-
      weightedSieveMain (111/100) (v40Cutoff y))) hC0
  unfold v44Denominator
  nlinarith only [he,hm,hl]

theorem v44_main_with_reserve {y : ℝ} (hy : v40Scale ≤ y) :
    (Real.log y)^2+(9753984/10^6)*Real.log y-5300767/10^6-
      (458/5)*y^(-(1/2:ℝ)) + v44Reserve y ≤
      48*twinConstant*weightedSieveMain (111/100) (v40Cutoff y) := by
  have hy0 := v40_scale_positive.trans_le hy
  have hl : 0 ≤ Real.log y := Real.log_nonneg
    ((by norm_num [v40Scale] : (1:ℝ) ≤ v40Scale).trans hy)
  have hb : 0 ≤ actualSieveA1 := le_trans (by norm_num) Certificate72.linear_coefficient_enclosure.1
  have hc : 0 ≤ actualSieveA0 := le_trans (by norm_num) Certificate72.constant_coefficient_enclosure.1
  have hp := polynomialAbelMain_lower (a:=actualSieveA2)
    (by norm_num : (0:ℝ)<111/100) (by norm_num) (v40_cutoff_ge_one hy)
    laurent_leading_coefficient_pos.le hb hc
  change _ ≤ polynomialAbelMain _ _ actualSieveA2 actualSieveA1 actualSieveA0 at hp
  rw [← weightedSieveMain_eq_polynomialAbelMain (v40_cutoff_ge_one hy)] at hp
  have h := mul_le_mul_of_nonneg_left hp
    (show 0 ≤ 4/actualSieveA2 from div_nonneg (by norm_num) laurent_leading_coefficient_pos.le)
  rw [v40_normalize_main actualSieveA2 actualSieveA1 actualSieveA0
    (linearKernelIntegral (111/100)) (linearKernelLogIntegral (111/100)) (111/100)
    hy0 laurent_leading_coefficient_pos.ne' (by norm_num)] at h
  conv_rhs at h => rw [normalization_factor]
  change (Real.log y)^2+(2*abelLinear-2*Real.log v40Scale)*Real.log y+
    ((Real.log v40Scale)^2-2*abelLinear*Real.log v40Scale+4*abelConstant)-
    ((4/actualSieveA2)*((2*actualSieveA2+actualSieveA0)/(111/100))*Real.sqrt v40Scale)*
      y^(-(1/2:ℝ)) ≤ _ at h
  have hlc := mul_le_mul_of_nonneg_right v44_linear_coefficient_reserve hl
  have he := mul_le_mul_of_nonneg_right v40_endpoint_coefficient_upper
    (Real.rpow_nonneg hy0.le (-(1/2:ℝ)))
  unfold v44Reserve
  linarith only [h,hlc,he,v44_constant_coefficient_reserve]

theorem v44_denominator_with_reserve_le_actual {y : ℝ} (hy : v40Scale ≤ y) :
    v44Denominator y+v44Reserve y ≤
      48*twinConstant*weightedFiveRoughJ (111/100) (v40Cutoff y) := by
  have he := v44_combined_remainder hy
  have hm := v44_main_with_reserve hy
  have hC0 : 0 ≤ 48*twinConstant := by have := twinConstant_pos; positivity
  have hl := mul_le_mul_of_nonneg_left
    (neg_abs_le (weightedFiveRoughJ (111/100) (v40Cutoff y)-
      weightedSieveMain (111/100) (v40Cutoff y))) hC0
  unfold v44Denominator
  nlinarith only [he,hm,hl]

theorem v40_denominator_le_v44 {y : ℝ} (hy : 500000000000 ≤ y) :
    v40Denominator y ≤ v44Denominator y := by
  have hy0 : 0 ≤ y := by linarith
  have hl : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  have hp := Real.rpow_nonneg hy0 (-(1/8:ℝ))
  have hm : min ((1628458/1000)*y^(-(1/8:ℝ))) ((4920007/100)*y^(-(1/5:ℝ))) ≤
      min ((81423/50)*y^(-(1/8:ℝ))) ((4920007/100)*y^(-(1/5:ℝ))) := by
    apply min_le_min_right
    nlinarith only [hp]
  unfold v40Denominator v44Denominator
  linarith only [hl,hm]

theorem v44_denominator_positive {y : ℝ} (hy : 500000000000 ≤ y) :
    0 < v44Denominator y :=
  (v40_denominator_positive_from_threshold hy).trans_le (v40_denominator_le_v44 hy)

theorem v44_sieve_bound {y : ℝ} (hy : v40Scale ≤ y) (hD : 0 < v44Denominator y) :
    v40IntervalSieveBound (v40Cutoff y) y ≤ 8*twinConstant*y/v44Denominator y := by
  have hy0 := v40_scale_positive.trans_le hy
  have hJ := v40KernelSum_pos hy
  rw [v40IntervalSieveBound_eq_kernel hy0,div_le_div_iff₀ (by positivity) hD]
  have h := mul_le_mul_of_nonneg_left (v44_denominator_le_actual hy) hy0.le
  rw [← v40_kernel_sum_eq] at h
  nlinarith only [h]

/-- A clean interval above the new cutoff: both analytic remainder branches
are now connected to the actual twin-prime count. -/
theorem v44_clean_count {x y : ℝ} (hy : v40Scale ≤ y)
    (hQ : 3 ≤ v40Cutoff y) (hD : 0 < v44Denominator y) (hx : v40Cutoff y ≤ x) :
    ((twinPrimeCount (x+y)-twinPrimeCount x:ℕ):ℝ) <
      8*twinConstant*y/v44Denominator y := by
  rw [twinPrimeCount_difference (by linarith) (v40_scale_positive.trans_le hy).le,
    twinPrimeInterval_card_eq_large hQ hx]
  exact (large_interval_card_strict (v40_scale_positive.trans_le hy).le hQ).trans_le
    (v44_sieve_bound hy hD)

theorem v44_clean_count_from_threshold {x y : ℝ} (hy : 500000000000 ≤ y)
    (hx : v40Cutoff y ≤ x) :
    ((twinPrimeCount (x+y)-twinPrimeCount x:ℕ):ℝ) <
      8*twinConstant*y/v44Denominator y :=
  v44_clean_count (by norm_num [v40Scale]; linarith only [hy])
    (v40_cutoff_ge_three hy) (v44_denominator_positive hy) hx

theorem v44_clean_interval_sqrt {x y : ℝ} (hy : 500000000000 ≤ y)
    (hx : (40875/100000)*Real.sqrt y ≤ x) :
    ((twinPrimeCount (x+y)-twinPrimeCount x:ℕ):ℝ) <
      8*twinConstant*y/v44Denominator y :=
  v44_clean_count_from_threshold hy
    ((Certificate113Counts.v40_cutoff_le_040875_sqrt (by linarith)).trans hx)

theorem log_ten_enclosure : (230258508:ℝ)/10^8 ≤ Real.log 10 ∧
    Real.log 10 ≤ (230258510:ℝ)/10^8 := by
  have h := rational_log_certificate (x:=10) (q:=5/4)
    (lo:=230258508/10^8) (hi:=230258510/10^8) 3 24
    (by norm_num) (by norm_num [abs_div]) (by norm_num)
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,
      rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,
      rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
  norm_num at h ⊢
  exact h

/-- Self-contained replacement for the absent Goldbach.V54 donor. -/
theorem logarithm_fourth_reserve {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x)^4 ≤ 625*x^(3/10:ℝ) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hu : 0 ≤ Real.log x := Real.log_nonneg hx
  have he := Real.add_one_le_exp ((3/40)*Real.log x-1)
  have he' : (3/40)*Real.log x ≤ Real.exp ((3/40)*Real.log x-1) := by linarith only [he]
  have hp := pow_le_pow_left₀ (show 0 ≤ (3/40)*Real.log x by positivity) he' 4
  rw [← Real.exp_nat_mul] at hp
  have he4 : (4096/81:ℝ) ≤ Real.exp 4 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤4) 12
    have hq : (4096/81:ℝ) ≤ ∑ i ∈ Finset.range 12, (4:ℝ)^i / i.factorial := by
      norm_num [Finset.sum_range_succ,Nat.factorial]
    exact hq.trans h
  have hm := mul_le_mul_of_nonneg_right hp (Real.exp_pos 4).le
  rw [← Real.exp_add] at hm
  have hid : (4:ℝ)*((3/40)*Real.log x-1)+4 = Real.log x*(3/10) := by ring
  norm_num only [Nat.cast_ofNat] at hm
  rw [hid,← Real.rpow_def_of_pos hx0] at hm
  have hh := mul_le_mul_of_nonneg_right he4 (pow_nonneg (show 0 ≤ (3/40)*Real.log x by positivity) 4)
  nlinarith only [hm,hh]

theorem v44_reserve_positive {x : ℝ} (hx : 1 ≤ x) : 0 < v44Reserve x := by
  have h := Real.log_nonneg hx
  unfold v44Reserve
  linarith only [h]

theorem v44_denominator_upper {x : ℝ} (hx : 1 ≤ x) :
    v44Denominator x ≤ (Real.log x)^2+10*Real.log x := by
  have hl := Real.log_nonneg hx
  have hp : 0 ≤ min ((1628458/1000)*x^(-(1/8:ℝ)))
      ((4920007/100)*x^(-(1/5:ℝ))) := by positivity
  have hq : 0 ≤ (458/5)*x^(-(1/2:ℝ)) := by positivity
  unfold v44Denominator
  linarith only [hl,hp,hq]

theorem v44_pointwise_with_reserve {y : ℝ} (hy : 4000000000000000000 ≤ y) :
    (twinPrimeCount y:ℝ) < 8*twinConstant*y/(v44Denominator y+v44Reserve y)+
      (846109/100000000)*Real.sqrt y := by
  have hys : v40Scale ≤ y := by norm_num [v40Scale]; linarith only [hy]
  have hy0 : 0 < y := by linarith
  have hD := add_pos (v44_denominator_positive (by linarith : 500000000000 ≤ y))
    (v44_reserve_positive (by linarith : 1≤y))
  have hb : v40IntervalSieveBound (v40Cutoff y) y ≤
      8*twinConstant*y/(v44Denominator y+v44Reserve y) := by
    have hJ := v40KernelSum_pos hys
    rw [v40IntervalSieveBound_eq_kernel hy0,div_le_div_iff₀ (by positivity) hD]
    have h := mul_le_mul_of_nonneg_left (v44_denominator_with_reserve_le_actual hys) hy0.le
    rw [← v40_kernel_sum_eq] at h
    nlinarith only [h]
  have h := all_starts_exact_correction (x:=0) hy0.le (v40_cutoff_ge_three (by linarith : 500000000000≤y))
  have hz : (twinPrimeInterval 0 y).card = twinPrimeCount y := rfl
  rw [hz] at h
  have hc := Certificate113Counts.v40_small_twin_correction (a:=0) (b:=y) hy
  norm_num [show (3:ℝ)≤y by linarith] at h
  linarith only [h,hb,hc]

theorem v44_absorption_budget {x : ℝ} (hx : 4000000000000000000 ≤ x) :
    (846109/100000000)*v44Denominator x*(v44Denominator x+v44Reserve x) <
      8*twinConstant*Real.sqrt x*v44Reserve x := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hu := (Certificate77.log_x0_lower).trans (Real.log_le_log (by norm_num) hx)
  have hu0 : 0 < Real.log x := by linarith only [hu]
  have hD := v44_denominator_positive (by linarith : 500000000000≤x)
  have hR := v44_reserve_positive hx1
  have hC := Certificate89.manuscript_constant_interval.1.le
  have hC0 := twinConstant_pos
  have hdu := v44_denominator_upper hx1
  by_cases hb : x ≤ (10:ℝ)^23
  · have hut := Real.log_le_log hx0 hb
    rw [Real.log_pow] at hut
    norm_num only [Nat.cast_ofNat] at hut
    have hlu : Real.log x ≤ 53 := by linarith only [hut,log_ten_enclosure.2]
    have hDb : v44Denominator x ≤ 3339 := by nlinarith only [hdu,hlu,hu0]
    have hRb : v44Reserve x ≤ 1 := by unfold v44Reserve; linarith only [hlu]
    have hprod := mul_le_mul hDb (show v44Denominator x+v44Reserve x ≤ 3340 by linarith)
      (add_pos hD hR).le (by norm_num)
    have hs : (2000000000:ℝ) ≤ Real.sqrt x := by
      rw [← Real.sqrt_sq (by norm_num : (0:ℝ)≤2000000000)]
      apply Real.sqrt_le_sqrt
      norm_num
      exact hx
    have hrlo : (43/10^8)*(4283/100)+(85/10^8:ℝ) ≤ v44Reserve x := by
      unfold v44Reserve; linarith only [hu]
    have hlo := mul_le_mul (mul_le_mul hC hs (by norm_num) hC0.le) hrlo
      (by norm_num) (mul_nonneg hC0.le (Real.sqrt_nonneg _))
    nlinarith only [hprod,hlo]
  · have hbig : (10:ℝ)^23 ≤ x := le_of_not_ge hb
    have hut := Real.log_le_log (by positivity : (0:ℝ)<10^23) hbig
    rw [Real.log_pow] at hut
    norm_num only [Nat.cast_ofNat] at hut
    have hl : (5295/100:ℝ) ≤ Real.log x := by linarith only [hut,log_ten_enclosure.1]
    have hDb : v44Denominator x ≤ (119/100)*(Real.log x)^2 := by
      have hm := mul_le_mul_of_nonneg_right hl hu0.le
      nlinarith only [hdu,hm]
    have hRb : v44Denominator x+v44Reserve x ≤ (120/100)*(Real.log x)^2 := by
      have hm := mul_le_mul_of_nonneg_right hl hu0.le
      unfold v44Reserve
      nlinarith only [hdu,hm,hl]
    have hprod := mul_le_mul hDb hRb (add_pos hD hR).le (by positivity)
    have h4 := logarithm_fourth_reserve hx1
    have ha : (39810:ℝ) ≤ x^(1/5:ℝ) := by
      apply le_of_pow_le_pow_left₀ (n:=5) (by decide) (Real.rpow_nonneg hx0.le _)
      rw [← Real.rpow_mul_natCast hx0.le]
      norm_num
      norm_num at hbig
      linarith only [hbig]
    have hsplit : Real.sqrt x = x^(1/5:ℝ)*x^(3/10:ℝ) := by
      rw [← Real.rpow_add hx0,Real.sqrt_eq_rpow]
      norm_num
    have hs : (39810:ℝ)*x^(3/10:ℝ) ≤ Real.sqrt x := by
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg hx0.le _)
    have hrlo : (43/10^8)*(5295/100:ℝ) ≤ v44Reserve x := by
      unfold v44Reserve; linarith only [hl]
    have hlo := mul_le_mul (mul_le_mul hC hs (by positivity) hC0.le) hrlo
      (by positivity) (mul_nonneg hC0.le (Real.sqrt_nonneg _))
    have he : 0 < x^(3/10:ℝ) := Real.rpow_pos_of_pos hx0 _
    nlinarith only [hprod,h4,hlo,he]

/-- V44 pointwise count with the square-root correction absorbed. -/
theorem v44_pointwise_pure {x : ℝ} (hx : 4000000000000000000 ≤ x) :
    (twinPrimeCount x:ℝ) < 8*twinConstant*x/v44Denominator x := by
  have hD := v44_denominator_positive (by linarith : 500000000000≤x)
  have hR := v44_reserve_positive (by linarith : 1≤x)
  have hx0 : 0 < x := by linarith
  have hs := Real.sqrt_pos.mpr hx0
  have hbudget := mul_lt_mul_of_pos_right (v44_absorption_budget hx) hs
  have hsq := Real.sq_sqrt hx0.le
  have he : (846109/100000000)*Real.sqrt x <
      8*twinConstant*x/v44Denominator x-8*twinConstant*x/(v44Denominator x+v44Reserve x) := by
    rw [div_sub_div _ _ hD.ne' (add_pos hD hR).ne']
    apply (lt_div_iff₀ (mul_pos hD (add_pos hD hR))).mpr
    have heq : 8*twinConstant*Real.sqrt x*v44Reserve x*Real.sqrt x =
        8*twinConstant*x*v44Reserve x := by
      calc
        _ = 8*twinConstant*v44Reserve x*(Real.sqrt x)^2 := by ring
        _ = _ := by rw [hsq]; ring
    rw [heq] at hbudget
    nlinarith only [hbudget]
  linarith only [v44_pointwise_with_reserve hx,he]

end TwinBrunSieve.Certificate114Counts
