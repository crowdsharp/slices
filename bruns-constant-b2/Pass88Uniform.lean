import Pass88Moderate

namespace TwinBrunSieve.Certificate88
open MeasureTheory Certificate76

/-- Total variation of the Abel weight on the integration interval. -/
theorem weight_variation {θ a : ℝ} (hθ : 0<θ) (hθ2 : θ<2) (ha : 0≤a) (ha1 : a≤1) :
    (∫ v in a..1, |linearWeightSlope θ v|) = linearWeight θ a-linearWeight θ 1 := by
  have hmem v (hv : v ∈ Set.uIcc a 1) : 0 ≤ v := by
    rw [Set.uIcc_of_le ha1] at hv
    exact ha.trans hv.1
  have hi : IntervalIntegrable (linearWeightSlope θ) volume a 1 := ((linearWeightSlope_continuousOn hθ hθ2).mono
    (show Set.Icc a 1 ⊆ Set.Ici 0 by intro v hv; exact ha.trans hv.1)).intervalIntegrable_of_Icc ha1
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v hv => (linearWeight_hasDerivAt hθ hθ2 (hmem v hv) : HasDerivAt _ (linearWeightSlope θ v) v)) hi
  change (∫ v in a..1, linearWeightSlope θ v) = linearWeight θ 1-linearWeight θ a at hf
  calc
    _ = ∫ v in a..1, -linearWeightSlope θ v := intervalIntegral.integral_congr
      (fun v hv => abs_of_nonpos (linearWeightSlope_nonpos hθ hθ2 (hmem v hv)))
    _ = _ := by rw [intervalIntegral.integral_neg,hf]; ring

theorem uniform_abel_error {Q θ E : ℝ} (hQ : 1≤Q) (hθ : 0<θ) (hθ2 : θ<2) (hE : 0≤E)
    (he : ∀ u ∈ Set.Icc 1 Q, |actualSieveError u| ≤ E) :
    |weightedFiveRoughJ θ Q - weightedSieveMain θ Q| ≤ E := by
  have hQ0 : 0<Q := zero_lt_one.trans_le hQ
  have ha : 0<1/Q := one_div_pos.mpr hQ0
  have ha1 : 1/Q≤1 := (div_le_iff₀ hQ0).2 (by linarith)
  have hs : IntervalIntegrable (fun v => |linearWeightSlope θ v|) volume (1/Q) 1 := ((linearWeightSlope_continuousOn hθ hθ2).abs.mono
    (show Set.Icc (1/Q) 1 ⊆ Set.Ici 0 by intro v hv; exact ha.le.trans hv.1)).intervalIntegrable_of_Icc ha1
  have hm := intervalIntegral.integral_mono_on_of_le_Ioo ha1
    (actualSieveError_scaled_integrable hθ hθ2 hQ).norm (hs.const_mul E) (by
      intro v hv
      have h1 : 1 ≤ Q*v := by
        have h := mul_le_mul_of_nonneg_left hv.1.le hQ0.le
        rwa [show Q*(1/Q)=1 by field_simp] at h
      have h2 : Q*v ≤ Q := by simpa using mul_le_mul_of_nonneg_left hv.2.le hQ0.le
      simpa only [Real.norm_eq_abs,abs_mul] using
        mul_le_mul_of_nonneg_right (he _ ⟨h1,h2⟩) (abs_nonneg (linearWeightSlope θ v)))
  have hn := intervalIntegral.norm_integral_le_integral_norm (μ:=volume)
    (f:=fun v : ℝ => actualSieveError (Q*v)*linearWeightSlope θ v) ha1
  rw [Real.norm_eq_abs] at hn
  have hi := hn.trans hm
  rw [intervalIntegral.integral_const_mul,weight_variation hθ hθ2 ha.le ha1] at hi
  have hw := (linearWeight_bounds hθ hθ2 (by norm_num : (1:ℝ)∈Set.Icc 0 1)).1
  have hend := mul_le_mul_of_nonneg_right (he Q ⟨hQ,le_refl _⟩) hw.le
  have hv := mul_le_mul_of_nonneg_left (linearWeight_bounds hθ hθ2 ⟨ha.le,ha1⟩).2 hE
  rw [weightedFiveRoughJ_error_identity hθ hθ2 hQ,integral_scaled_unit hQ0]
  simp_rw [show ∀ v : ℝ, Q*v/Q=v from fun v => by field_simp]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_pos hw]
  linarith only [hi,hend,hv]
end TwinBrunSieve.Certificate88
