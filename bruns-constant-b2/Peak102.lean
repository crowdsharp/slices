import Polynomial102

namespace TwinBrunSieve.Certificate102
open Certificate90Fourier MeasureTheory Set
open scoped BigOperators
noncomputable def peakDensityLower (m : ℕ) (w : ℝ) : ℝ := ∑ k ∈ Finset.range (2*m), peakDensityTerm k w
noncomputable def peakPrimitive (m : ℕ) (b : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (2*m), (2*(-1:ℝ)^k/(2*k+2).factorial)*(b^(2*k+1)/(2*k+1:ℕ))

theorem cosineUpper_relation (m : ℕ) (w : ℝ) : w^2 * peakDensityLower m w = 2*(1-cosineUpper m w) := by
  unfold peakDensityLower cosineUpper
  rw [show (2*m+1:ℕ)=2*m+1 by rfl,Finset.sum_range_succ' (cosineTerm w) (2*m),Finset.mul_sum]
  simp only [cosineTerm,pow_zero,mul_zero,Nat.factorial_zero,Nat.cast_one,div_one,mul_one]
  rw [show 2*(1-((∑ k ∈ Finset.range (2*m), (-1:ℝ)^(k+1)*w^(2*(k+1))/(2*(k+1)).factorial)+1)) =
    ∑ k ∈ Finset.range (2*m), -2*((-1:ℝ)^(k+1)*w^(2*(k+1))/(2*(k+1)).factorial) by rw [← Finset.mul_sum]; ring]
  apply Finset.sum_congr rfl
  intro k _
  rw [show 2*(k+1)=2*k+2 by omega,pow_add w (2*k) 2,pow_succ (-1:ℝ) k]
  unfold peakDensityTerm
  ring

theorem peakDensity_lower {w : ℝ} {m : ℕ} (hw : 0<w) (hu : w≤4*(m:ℝ)+3) : peakDensityLower m w ≤ ‖uniformPeak w‖^2 := by
  rw [uniformPeak_sq hw.ne']
  apply (le_div_iff₀ (sq_pos_of_pos hw)).2
  rw [mul_comm,cosineUpper_relation]
  linarith only [cosine_upper_variable_order hw.le hu]

theorem peakPrimitive_lower {b : ℝ} {m : ℕ} (hb : 0≤b) (hu : b≤4*(m:ℝ)+3) :
    peakPrimitive m b ≤ ∫ w in Icc (0:ℝ) b, ‖uniformPeak w‖^2 := by
  have h (k : ℕ) : Continuous (peakDensityTerm k) := by unfold peakDensityTerm; fun_prop
  have he : (∫ w in Icc (0:ℝ) b, peakDensityLower m w) = peakPrimitive m b := by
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
end TwinBrunSieve.Certificate102
