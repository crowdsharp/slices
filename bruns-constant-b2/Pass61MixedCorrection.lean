import Pass61MixedMoments

namespace TwinBrunSieve.Certificate61
open Set MeasureTheory Filter Topology
open Certificate48 Certificate49 Certificate50 Certificate51 Certificate53 Certificate54 Certificate55 Certificate56 Certificate57 Certificate58 Certificate59 Certificate60

theorem sine_le_quintic {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x-x^3/6+x^5/120 := by
  rcases eq_or_lt_of_le hx with hz|hp
  · subst x; norm_num
  have h := (abs_le.mp (Certificate44.sin_taylor_error 4 hp)).2
  norm_num [Certificate44.sinTaylor,Certificate44.trigCoeff,Finset.sum_range_succ,Nat.factorial] at h
  linarith

theorem mixedPart_le_quintic {ell : ℝ} (hell : 0 ≤ ell) {v : ℝ} (hv : v ∈ Ioc 0 1) :
    2*kernelPart ell v*trianglePart ell v ≤
      2*ell*((1-v)*vaalerJhatContinuous v)-
      ((4/3)*Real.pi^2*ell^3)*(v^2*((1-v)*vaalerJhatContinuous v))+
      ((4/15)*Real.pi^4*ell^5)*(v^4*((1-v)*vaalerJhatContinuous v)) := by
  have hv0 : 0 < v := hv.1
  have hj := (profile_mem_Icc (Ioc_subset_Icc_self hv)).1
  have ht : 0 ≤ (1-v)*vaalerJhatContinuous v/(Real.pi*v) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hv.2) hj) (mul_nonneg Real.pi_pos.le hv.1.le)
  have h := mul_le_mul_of_nonneg_left
    (sine_le_quintic (x := 2*(Real.pi*ell*v)) (by positivity)) ht
  have he : 2*kernelPart ell v*trianglePart ell v =
      ((1-v)*vaalerJhatContinuous v/(Real.pi*v))*Real.sin (2*(Real.pi*ell*v)) := by
    rw [kernelPart,trianglePart,windowSpectrum_of_ne ell (ne_of_gt hv.1),Real.sin_two_mul]
    ring
  rw [he]
  convert h using 1
  field_simp [Real.pi_ne_zero,ne_of_gt hv0]
  <;> ring

/-- The negative cubic term survives integration because its weighted moment has a lower bound. -/
theorem mixedEnergy_le_quintic {ell : ℝ} (hell : 0 ≤ ell) :
    mixedEnergy ell ≤ (23/32)*ell-(7*Real.pi^2/180)*ell^3+(Real.pi^4/225)*ell^5 := by
  have hi2 : IntervalIntegrable (fun v : ℝ => v^2*((1-v)*vaalerJhatContinuous v)) volume 0 1 :=
    ((continuousOn_id.pow 2).mul profile_triangle_continuousOn).intervalIntegrable_of_Icc zero_le_one
  have hi4 : IntervalIntegrable (fun v : ℝ => v^4*((1-v)*vaalerJhatContinuous v)) volume 0 1 :=
    ((continuousOn_id.pow 4).mul profile_triangle_continuousOn).intervalIntegrable_of_Icc zero_le_one
  have hi0 := profile_triangle_intervalIntegrable.const_mul (2*ell)
  have h2 := hi2.const_mul ((4/3)*Real.pi^2*ell^3)
  have h4 := hi4.const_mul ((4/15)*Real.pi^4*ell^5)
  have h := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (mixedPart_intervalIntegrable ell)
    ((hi0.sub h2).add h4) (fun v hv => mixedPart_le_quintic hell ⟨hv.1,hv.2.le⟩)
  rw [intervalIntegral.integral_add (hi0.sub h2) h4,intervalIntegral.integral_sub hi0 h2,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at h
  have hm0 := mul_le_mul_of_nonneg_left profile_triangle_integral_le_23_64 (show 0 ≤ 2*ell by positivity)
  have hm2 := mul_le_mul_of_nonneg_left profile_triangle_second_moment_ge
    (show 0 ≤ (4/3)*Real.pi^2*ell^3 by positivity)
  have hm4 := mul_le_mul_of_nonneg_left profile_triangle_fourth_moment_le
    (show 0 ≤ (4/15)*Real.pi^4*ell^5 by positivity)
  change mixedEnergy ell ≤ _ at h
  nlinarith

/-- A fifth-degree energy envelope that retains cancellation in the mixed term. -/
theorem centeredEnergy_le_quintic_envelope {ell : ℝ} (hell : 0 ≤ ell) :
    centeredEnergy ell ≤ (129/160-Real.pi^2/15)*ell^2+(23/16)*ell+2/3-
      (7*Real.pi^2/90)*ell^3+(2*Real.pi^4/315)*ell^4+(2*Real.pi^4/225)*ell^5 := by
  rw [centeredEnergy_eq_parts hell]
  nlinarith [kernelEnergy_le_refined_square hell,mixedEnergy_le_quintic hell,triangleEnergy_le_quartic hell]

theorem centeredEnergy_le_rational_quintic {ell : ℝ} (hell : 0 ≤ ell) :
    centeredEnergy ell ≤ (367/2400)*ell^2+(23/16)*ell+2/3-
      (343/450)*ell^3+(40/63)*ell^4+(8/9)*ell^5 := by
  have hl : (49/5 : ℝ) ≤ Real.pi^2 := by nlinarith [Real.pi_gt_d2]
  have hu : Real.pi^4 ≤ (100 : ℝ) := by
    have hm := mul_nonneg (sub_nonneg.mpr pi_sq_lt_ten.le) (show 0 ≤ 10+Real.pi^2 by positivity)
    nlinarith
  have h2 := mul_le_mul_of_nonneg_right hl (sq_nonneg ell)
  have h3 := mul_le_mul_of_nonneg_right hl (pow_nonneg hell 3)
  have h4 := mul_le_mul_of_nonneg_right hu (pow_nonneg hell 4)
  have h5 := mul_le_mul_of_nonneg_right hu (pow_nonneg hell 5)
  nlinarith [centeredEnergy_le_quintic_envelope hell]

/-- Monotonicity of the low-degree part, while retaining the signed cubic correction. -/
theorem short_cubic_at_most_half {ell : ℝ} (hell : 0 ≤ ell) (hs : ell ≤ 1/2) :
    (7/16)*ell+(367/2400)*ell^2-(343/450)*ell^3 ≤
      (7/16)*(1/2 : ℝ)+(367/2400)*(1/2 : ℝ)^2-(343/450)*(1/2 : ℝ)^3 := by
  have hprod := mul_nonneg hell (sub_nonneg.mpr hs)
  have hb : 0 ≤ (7/16 : ℝ)+(367/2400)*(1/2+ell)-(343/450)*(1/4+ell/2+ell^2) := by
    nlinarith
  have hm := mul_nonneg (sub_nonneg.mpr hs) hb
  nlinarith

theorem centeredEnergy_le_short_half {ell : ℝ} (hell : 0 ≤ ell) (hs : ell ≤ 1/2) :
    centeredEnergy ell ≤ ell+180599/201600 := by
  have h4 : ell^4 ≤ (1/2 : ℝ)^4 := by gcongr
  have h5 : ell^5 ≤ (1/2 : ℝ)^5 := by gcongr
  nlinarith [centeredEnergy_le_rational_quintic hell,short_cubic_at_most_half hell hs]

theorem centeredEnergy_lt_08988_to_half {ell : ℝ} (hell : 0 ≤ ell) (hs : ell ≤ 1/2) :
    centeredEnergy ell < ell+8988/10000 :=
  (centeredEnergy_le_short_half hell hs).trans_lt (by norm_num)

end TwinBrunSieve.Certificate61
