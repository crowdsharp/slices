import Pass90RegularPeak
import Pass90PeakPolynomial

namespace TwinBrunSieve.Certificate90Fourier
open MeasureTheory Set
open scoped BigOperators

theorem uniformPeak_continuous : Continuous uniformPeak := by
  apply continuous_parametric_integral_of_continuous _ isCompact_Icc
  unfold Function.uncurry regularPhase
  fun_prop

theorem uniformPeak_norm_le_one (w : ℝ) : ‖uniformPeak w‖≤1 := by
  calc
    _ ≤ ∫ t in Icc (0:ℝ) 1, ‖regularPhase w t‖ := norm_integral_le_integral_norm _
    _ = _ := by simp [phase_norm,Real.volume_Icc]

theorem uniformPeak_sq {w : ℝ} (hw : w≠0) : ‖uniformPeak w‖^2 = 2*(1-Real.cos w)/w^2 := by
  have h : (w:ℂ)*Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hw) Complex.I_ne_zero
  have hh := integral_exp_mul_complex (a:=(0:ℝ)) (b:=1) h
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc] at hh
  have he : uniformPeak w = (Complex.exp ((w:ℂ)*Complex.I)-1)/((w:ℂ)*Complex.I) := by
    simpa only [uniformPeak,regularPhase,Complex.ofReal_one,Complex.ofReal_zero,mul_one,one_mul,zero_mul,mul_zero,Complex.exp_zero,
      mul_comm ((w:ℂ)*Complex.I)] using hh
  rw [he,norm_div,div_pow,← Complex.normSq_eq_norm_sq,Complex.normSq_sub]
  have hz : Complex.normSq (Complex.exp ((w:ℂ)*Complex.I))=1 := by
    rw [Complex.normSq_eq_norm_sq,Complex.norm_exp]; simp
  simp [hz,norm_mul,Real.norm_eq_abs,sq_abs]
  ring

noncomputable def peakDensityTerm (k : ℕ) (w : ℝ) : ℝ :=
  (2*(-1:ℝ)^k/(2*k+2).factorial)*w^(2*k)
noncomputable def peakDensityLower (w : ℝ) : ℝ := ∑ k ∈ Finset.range 24, peakDensityTerm k w
noncomputable def peakPrimitive (b : ℝ) : ℝ :=
  ∑ k ∈ Finset.range 24, (2*(-1:ℝ)^k/(2*k+2).factorial)*(b^(2*k+1)/(2*k+1:ℕ))

theorem cosineUpper_relation (w : ℝ) : w^2 * peakDensityLower w = 2*(1-cosineUpper w) := by
  unfold peakDensityLower cosineUpper
  rw [show (25:ℕ)=24+1 by decide,Finset.sum_range_succ' (cosineTerm w) 24,Finset.mul_sum]
  simp only [cosineTerm,pow_zero,mul_zero,Nat.factorial_zero,Nat.cast_one,div_one,mul_one]
  rw [show 2*(1-((∑ k ∈ Finset.range 24, (-1:ℝ)^(k+1)*w^(2*(k+1))/(2*(k+1)).factorial)+1)) =
    ∑ k ∈ Finset.range 24, -2*((-1:ℝ)^(k+1)*w^(2*(k+1))/(2*(k+1)).factorial) by rw [← Finset.mul_sum]; ring]
  apply Finset.sum_congr rfl
  intro k _
  rw [show 2*(k+1)=2*k+2 by omega,pow_add w (2*k) 2,pow_succ (-1:ℝ) k]
  unfold peakDensityTerm
  ring

theorem peakDensity_lower {w : ℝ} (hw : 0<w) (hu : w≤16) : peakDensityLower w ≤ ‖uniformPeak w‖^2 := by
  rw [uniformPeak_sq hw.ne']
  apply (le_div_iff₀ (sq_pos_of_pos hw)).2
  rw [mul_comm,cosineUpper_relation]
  linarith only [cosine_upper_on_window hw.le hu]

theorem peakPrimitive_lower {b : ℝ} (hb : 0≤b) (hu : b≤16) :
    peakPrimitive b ≤ ∫ w in Icc (0:ℝ) b, ‖uniformPeak w‖^2 := by
  have h (k : ℕ) : Continuous (peakDensityTerm k) := by unfold peakDensityTerm; fun_prop
  have he : (∫ w in Icc (0:ℝ) b, peakDensityLower w) = peakPrimitive b := by
    unfold peakDensityLower peakPrimitive
    rw [integral_finset_sum _ (fun k _ => (h k).continuousOn.integrableOn_compact isCompact_Icc)]
    apply Finset.sum_congr rfl
    intro k _
    simp only [peakDensityTerm,integral_const_mul]
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hb,integral_pow]
    simp
  rw [← he,integral_Icc_eq_integral_Ioo,integral_Icc_eq_integral_Ioo]
  apply setIntegral_mono_on _ _ measurableSet_Ioo (fun w hw => peakDensity_lower hw.1 (hw.2.le.trans hu))
  · exact (continuous_finset_sum _ (fun k _ => h k)).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioo_subset_Icc_self
  · exact ((uniformPeak_continuous.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
end TwinBrunSieve.Certificate90Fourier
