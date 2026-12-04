import Pass57SquareCorrection
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace TwinBrunSieve.Certificate57
open Set MeasureTheory Filter Topology
open Certificate48 Certificate49 Certificate50 Certificate51 Certificate53 Certificate54 Certificate55 Certificate56

/-- Half-line correction: the regularized profile followed by its inverse-square tail. -/
noncomputable def correctionExtension (v : ℝ) : ℝ :=
  (Ioc (0 : ℝ) 1).indicator squareCorrection v-
    (Ioi (1 : ℝ)).indicator (fun u : ℝ => 1/u^2) v

theorem real_rpow_neg_two (v : ℝ) : v^(-2 : ℝ) = 1/v^2 := by
  rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num,Real.rpow_intCast]
  norm_num [zpow_neg,one_div]
  rfl

theorem inverse_square_tail_integrable : IntegrableOn (fun v : ℝ => 1/v^2) (Ioi 1) := by
  have h := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)
  simpa only [real_rpow_neg_two] using h

theorem inverse_square_tail_integral : (∫ v in Ioi (1 : ℝ), 1/v^2) = 1 := by
  have h := integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)
  norm_num [real_rpow_neg_two] at h ⊢
  exact h

theorem correctionExtension_integrable : Integrable correctionExtension := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp squareCorrection_intervalIntegrable
  exact (hi.integrable_indicator measurableSet_Ioc).sub
    (inverse_square_tail_integrable.integrable_indicator measurableSet_Ioi)

theorem correctionExtension_integral :
    (∫ v : ℝ, correctionExtension v) = Real.pi^2*(vaalerEnergyConstant-4/3) := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp squareCorrection_intervalIntegrable
  simp only [correctionExtension]
  rw [integral_sub (hi.integrable_indicator measurableSet_Ioc)
    (inverse_square_tail_integrable.integrable_indicator measurableSet_Ioi),
    integral_indicator measurableSet_Ioc,integral_indicator measurableSet_Ioi,
    ← intervalIntegral.integral_of_le zero_le_one,squareCorrection_integral,inverse_square_tail_integral]
  ring

theorem squareCorrection_eq_Ioc {v : ℝ} (hv : v ∈ Ioc 0 1) :
    squareCorrection v = (squareProfile v-1)/v^2 := by
  rcases lt_or_eq_of_le hv.2 with hlt|heq
  · exact squareCorrection_eq ⟨hv.1,hlt⟩
  · subst v; simp [squareCorrection_endpoints.2,squareProfile_endpoints.2]

theorem correctionExtension_sine_identity (ell v : ℝ) :
    correctionExtension v*(Real.sin (Real.pi*ell*v))^2 = Real.pi^2*
      ((Ioc (0 : ℝ) 1).indicator (fun u => (kernelPart ell u)^2) v-
       (Ioi (0 : ℝ)).indicator (fun u => (windowSpectrum ell u)^2) v) := by
  by_cases hv : 0 < v
  · have hn := ne_of_gt hv
    by_cases hv1 : v ≤ 1
    · have hmem : v ∈ Ioc (0 : ℝ) 1 := ⟨hv,hv1⟩
      simp only [correctionExtension,indicator_of_mem hmem,
        indicator_of_not_mem (show v ∉ Ioi (1 : ℝ) by exact not_lt.mpr hv1),sub_zero,
        indicator_of_mem (show v ∈ Ioi (0 : ℝ) from hv),squareCorrection_eq_Ioc hmem,
        kernelPart,windowSpectrum_of_ne ell hn,squareProfile]
      field_simp
      <;> ring
    · have hmem : v ∈ Ioi (1 : ℝ) := lt_of_not_ge hv1
      simp only [correctionExtension,indicator_of_not_mem (show v ∉ Ioc (0 : ℝ) 1 by simpa [mem_Ioc,hv] using hv1),
        indicator_of_mem hmem,indicator_of_mem (show v ∈ Ioi (0 : ℝ) from hv),zero_sub,
        windowSpectrum_of_ne ell hn]
      field_simp
      <;> ring
  · have hnot : v ∉ Ioc (0 : ℝ) 1 := fun h => hv h.1
    have hnot1 : v ∉ Ioi (1 : ℝ) := by intro h; exact hv (lt_trans zero_lt_one h)
    simp [correctionExtension,indicator_of_not_mem hnot,indicator_of_not_mem hnot1,
      indicator_of_not_mem (show v ∉ Ioi (0 : ℝ) from hv)]

/-- Exact identity for the squared-kernel defect, including the entire omitted frequency tail. -/
theorem kernelEnergy_correction_identity {ell : ℝ} (hell : 0 ≤ ell) :
    Real.pi^2*(kernelEnergy ell-ell/2) =
      ∫ v : ℝ, correctionExtension v*(Real.sin (Real.pi*ell*v))^2 := by
  simp_rw [correctionExtension_sine_identity]
  have hk := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (kernelPart_sq_intervalIntegrable ell)
  have hw := (windowSpectrum_sq_integrable ell).integrableOn (s := Ioi (0 : ℝ))
  rw [integral_const_mul,integral_sub (hk.integrable_indicator measurableSet_Ioc)
    (hw.integrable_indicator measurableSet_Ioi),integral_indicator measurableSet_Ioc,
    integral_indicator measurableSet_Ioi,windowSpectrum_sq_half_integral hell,
    ← intervalIntegral.integral_of_le zero_le_one]
  rfl

theorem correctionExtension_cosine_integrable (ell : ℝ) :
    Integrable (fun v => correctionExtension v*Real.cos (2*Real.pi*ell*v)) := by
  simp_rw [mul_comm (correctionExtension _)]
  apply correctionExtension_integrable.bdd_mul' (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
  filter_upwards [] with v
  simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one (2*Real.pi*ell*v)

/-- The certified additive constant is the nonoscillatory squared-kernel correction. -/
theorem kernelEnergy_cosine_correction {ell : ℝ} (hell : 0 ≤ ell) :
    2*kernelEnergy ell-ell = vaalerEnergyConstant-4/3-
      (1/Real.pi^2)*(∫ v : ℝ, correctionExtension v*Real.cos (2*Real.pi*ell*v)) := by
  have he : (fun v => correctionExtension v*(Real.sin (Real.pi*ell*v))^2) =
      (fun v => (1/2 : ℝ)*(correctionExtension v-correctionExtension v*Real.cos (2*Real.pi*ell*v))) := by
    funext v
    rw [show 2*Real.pi*ell*v = 2*(Real.pi*ell*v) by ring,Real.cos_two_mul]
    linear_combination correctionExtension v * Real.sin_sq_add_cos_sq (Real.pi*ell*v)
  have h := kernelEnergy_correction_identity hell
  rw [he,integral_const_mul,integral_sub correctionExtension_integrable
    (correctionExtension_cosine_integrable ell),correctionExtension_integral] at h
  have hp : Real.pi^2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  apply (mul_left_cancel₀ hp)
  field_simp
  nlinarith

end TwinBrunSieve.Certificate57
