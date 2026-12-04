import Pass57EnergyLimit

namespace TwinBrunSieve.Certificate58
open Set MeasureTheory Filter Topology
open Certificate48 Certificate49 Certificate50 Certificate51 Certificate53 Certificate54 Certificate55 Certificate56 Certificate57

noncomputable def squareCorrectionSlope (v : ℝ) : ℝ :=
  (squareProfileSlope v*v-2*(squareProfile v-1))/v^3

theorem squareProfile_continuousOn : ContinuousOn squareProfile (Icc 0 1) :=
  vaalerJhatContinuous_continuousOn.pow 2

theorem squareCorrection_hasDerivAt {v : ℝ} (hv : v ∈ Ioo 0 1) :
    HasDerivAt squareCorrection (squareCorrectionSlope v) v := by
  have hn := ne_of_gt hv.1
  have h := ((squareProfile_hasDerivAt hv).sub_const 1).div ((hasDerivAt_id v).pow 2) (pow_ne_zero 2 hn)
  have he : squareCorrection =ᶠ[𝓝 v] (fun u => (squareProfile u-1)/u^2) := by
    filter_upwards [Ioo_mem_nhds hv.1 hv.2] with u hu
    exact squareCorrection_eq hu
  convert h.congr_of_eventuallyEq he using 1
  dsimp only [squareCorrectionSlope,id_eq]
  field_simp
  <;> ring

theorem squareProfileSlope_div_monotone_half :
    MonotoneOn (fun v : ℝ => squareProfileSlope v/v) (Ioc 0 (1/2)) := by
  intro a ha b hb hab
  have ha' : a ∈ Ioo (0 : ℝ) 1 := ⟨ha.1,by linarith [ha.2]⟩
  have hb' : b ∈ Ioo (0 : ℝ) 1 := ⟨hb.1,by linarith [hb.2]⟩
  have hj : vaalerJhatContinuous b ≤ vaalerJhatContinuous a := by
    rw [vaalerJhatContinuous_eq ha',vaalerJhatContinuous_eq hb']
    exact vaalerJhatCore_strictAntiOn.antitoneOn ha' hb' hab
  have hr := vaalerJhatSlope_div_strictMonoOn.monotoneOn ha hb hab
  have ha0 := (profile_mem_Icc (Ioo_subset_Icc_self ha')).1
  have hb0 := (profile_mem_Icc (Ioo_subset_Icc_self hb')).1
  have hra : vaalerJhatSlope a/a ≤ 0 := div_nonpos_of_nonpos_of_nonneg (vaalerJhatSlope_neg ha').le ha.1.le
  have hmul : vaalerJhatContinuous a*(vaalerJhatSlope a/a) ≤
      vaalerJhatContinuous b*(vaalerJhatSlope b/b) :=
    (mul_le_mul_of_nonpos_right hj hra).trans (mul_le_mul_of_nonneg_left hr hb0)
  simpa only [squareProfileSlope,slopeContinuous_eq ha',slopeContinuous_eq hb',
    mul_div_assoc,mul_assoc] using mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 2)

/-- Cauchy's mean value theorem controls the correction quotient by its endpoint slope ratio. -/
theorem squareCorrection_le_slope_ratio {v : ℝ} (hv : v ∈ Ioc 0 (1/2)) :
    squareCorrection v ≤ squareProfileSlope v/(2*v) := by
  have hv' : v ∈ Ioo (0 : ℝ) 1 := ⟨hv.1,by linarith [hv.2]⟩
  have hc : ContinuousOn squareProfile (Icc 0 v) :=
    squareProfile_continuousOn.mono (by intro u hu; exact ⟨hu.1,hu.2.trans hv'.2.le⟩)
  have hd (u : ℝ) (hu : u ∈ Ioo 0 v) := squareProfile_hasDerivAt (show u ∈ Ioo (0 : ℝ) 1 from ⟨hu.1,hu.2.trans hv'.2⟩)
  have hg (u : ℝ) : HasDerivAt (fun x : ℝ => x^2) (2*u) u := by
    convert (hasDerivAt_id u).pow 2 using 1 <;> simp
  obtain ⟨c,hc',he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope squareProfile squareProfileSlope hv.1 hc hd
    (fun u : ℝ => u^2) (fun u => 2*u) (by fun_prop) (fun u _ => hg u)
  have hn : v ≠ 0 := ne_of_gt hv.1
  have hcn : c ≠ 0 := ne_of_gt hc'.1
  have hq : squareCorrection v = squareProfileSlope c/(2*c) := by
    rw [squareCorrection_eq hv',squareProfile_endpoints.1] at *
    norm_num at he
    apply (div_eq_div_iff (pow_ne_zero 2 hn) (mul_ne_zero (by norm_num) hcn)).mpr
    nlinarith [he]
  rw [hq]
  have hm := squareProfileSlope_div_monotone_half ⟨hc'.1,hc'.2.le.trans hv.2⟩ hv hc'.2.le
  have heq (u : ℝ) : squareProfileSlope u/(2*u) = (squareProfileSlope u/u)/2 := by ring
  simp_rw [heq]
  exact div_le_div_of_nonneg_right hm (by norm_num)

theorem squareCorrectionSlope_nonneg_half {v : ℝ} (hv : v ∈ Ioc 0 (1/2)) :
    0 ≤ squareCorrectionSlope v := by
  have hv' : v ∈ Ioo (0 : ℝ) 1 := ⟨hv.1,by linarith [hv.2]⟩
  have h := squareCorrection_le_slope_ratio hv
  rw [squareCorrection_eq hv'] at h
  have hh := (div_le_div_iff₀ (sq_pos_of_pos hv.1) (mul_pos (by norm_num) hv.1)).mp h
  have hnum : 0 ≤ squareProfileSlope v*v-2*(squareProfile v-1) := by
    exact (mul_nonneg_iff_of_pos_left hv.1).mp (by nlinarith : 0 ≤ v*(squareProfileSlope v*v-2*(squareProfile v-1)))
  exact div_nonneg hnum (pow_nonneg hv.1.le 3)

end TwinBrunSieve.Certificate58
