import BrunV44Chord114

open Set MeasureTheory
open TwinBrunSieve.Certificate114Brun

namespace TwinBrunSieve.MasterCoordinator

/-- Keep nine units of the denominator shift on the far tail. -/
theorem far_density_bound {C u : ℝ} (hC : 0 ≤ C) (hu : 100000 ≤ u) :
    densityV44 C u ≤ 16*C*u^(-2:ℝ) - (144*C)*u^(-3:ℝ) := by
  have hp : 0 < u := by linarith
  have hs := shiftV44_start (show 214/5 ≤ u by linarith)
  have hden : 0 < u + shiftV44 u := by linarith
  have hfactor : 0 ≤ (u-9)*(shiftV44 u-939/100) :=
    mul_nonneg (by linarith) (by linarith)
  have hpoly : u^2 ≤ (u-9)*(u+shiftV44 u) := by nlinarith only [hfactor,hu]
  have hfrac : 1/(u*(u+shiftV44 u)) ≤ (u-9)/u^3 := by
    apply (div_le_div_iff₀ (mul_pos hp hden) (pow_pos hp _)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hpoly hp.le]
  have hscale := mul_le_mul_of_nonneg_left hfrac (show 0 ≤ 16*C by positivity)
  have hp3 : u^(3:ℝ) = u^3 := Real.rpow_natCast u 3
  rw [Real.rpow_neg hp.le, Real.rpow_two, Real.rpow_neg hp.le, hp3]
  unfold densityV44
  convert hscale using 1 <;> field_simp
  ring

/-- Integrating the cubic saving gives an explicit improvement at 100,000. -/
theorem far_integral_bound {C : ℝ} (hC : 0 ≤ C) :
    (∫ u in Ioi (100000:ℝ), densityV44 C u) ≤
      16*C/100000 - 72*C/100000^2 := by
  have h₂ := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1)
    (by norm_num : 0 < (100000:ℝ))).const_mul (16*C)
  have h₃ := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3:ℝ) < -1)
    (by norm_num : 0 < (100000:ℝ))).const_mul (144*C)
  have h := setIntegral_mono_on (densityV44_integrable_tail hC (by norm_num : (214/5:ℝ) ≤ 100000))
    (h₂.sub h₃) measurableSet_Ioi (fun u hu => far_density_bound hC (le_of_lt hu))
  calc
    _ ≤ ∫ u in Ioi (100000:ℝ), 16*C*u^(-2:ℝ) - (144*C)*u^(-3:ℝ) := h
    _ = _ := by
      rw [integral_sub h₂ h₃, integral_const_mul, integral_const_mul,
        integral_Ioi_rpow_of_lt (by norm_num) (by norm_num),
        integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)]
      norm_num
      ring

/-- The original 543-cell certificate also bounds the actual-constant integral
on its finite interval after exact linear rescaling. -/
theorem actual_finite_integral :
    (∫ u in (42832826/1000000:ℝ)..100000, densityV44 twinConstant u) ≤
      (twinConstant / (cHiV44:ℝ)) * (4446085489781/10^13) := by
  have hp : 0 < (cHiV44:ℝ) := by norm_num [cHiV44]
  have heq : densityV44 twinConstant = fun u =>
      (twinConstant/(cHiV44:ℝ)) * densityV44 (cHiV44:ℝ) u := by
    funext u
    unfold densityV44
    simp only [div_eq_mul_inv]
    calc
      _ = (16*twinConstant*(u*(u+shiftV44 u))⁻¹) * ((cHiV44:ℝ)⁻¹*(cHiV44:ℝ)) := by rw [inv_mul_cancel₀ hp.ne', mul_one]
      _ = _ := by ring
  rw [heq, intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left v44_chord_integral_543 (div_nonneg twinConstant_pos.le hp.le)

/-- The established wide enclosure suffices for the exact Pass114 integral
target once the shift saving is retained. -/
theorem v44_log_integral_sharpened :
    (∫ u in Ioi (Real.log Certificate77.x0), densityV44 twinConstant u) ≤
      (444819799508:ℝ)/10^12 := by
  let L : ℝ := 42832826/1000000
  have hL : (214/5:ℝ) ≤ L := by norm_num [L]
  have hlog : L ≤ Real.log Certificate77.x0 := Certificate77.log_x0_lower
  have hLT : L ≤ 100000 := by norm_num [L]
  have hi := densityV44_integrable_tail twinConstant_pos.le hL
  have hmono : (∫ u in Ioi (Real.log Certificate77.x0), densityV44 twinConstant u) ≤
      ∫ u in Ioi L, densityV44 twinConstant u := by
    apply setIntegral_mono_set hi _ (Filter.Eventually.of_forall (fun _ h => lt_of_le_of_lt hlog h))
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u hu
    exact (densityV44_bounds twinConstant_pos.le (hL.trans (le_of_lt hu))).1
  apply hmono.trans
  rw [← Ioc_union_Ioi_eq_Ioi hLT, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hi.mono_set Ioc_subset_Ioi_self) (densityV44_integrable_tail twinConstant_pos.le (by norm_num)),
    ← intervalIntegral.integral_of_le hLT]
  apply (add_le_add actual_finite_integral (far_integral_bound twinConstant_pos.le)).trans
  have hc := Certificate89.manuscript_constant_interval.2.le
  norm_num [cHiV44] at hc ⊢
  linarith only [hc]

end TwinBrunSieve.MasterCoordinator
