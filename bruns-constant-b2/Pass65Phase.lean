import Pass64CurvatureSign
import Pass62CurvatureMass

namespace TwinBrunSieve.Certificate65
open Set MeasureTheory
open Certificate48 Certificate49 Certificate50 Certificate53 Certificate54 Certificate55 Certificate56 Certificate59 Certificate60 Certificate61 Certificate62 Certificate64

theorem curvature_sine_phase (k : ℝ) :
    |∫ v in (0 : ℝ)..1, profileCurvature v*Real.sin (k*v)| ≤
      |Real.cos (k/2)| * curvatureMass := by
  let g := fun v : ℝ => profileCurvature v*Real.sin ((k*v-k*(1-v))/2)
  have hi := curvature_intervalIntegrable_subinterval (a := 0) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
  have hg : IntervalIntegrable g volume 0 (1/2) := hi.mul_continuousOn (show ContinuousOn (fun v : ℝ => Real.sin ((k*v-k*(1-v))/2)) _ by fun_prop)
  have he (v : ℝ) : profileCurvature v*Real.sin (k*v)+profileCurvature (1-v)*Real.sin (k*(1-v)) =
      (2*Real.cos (k/2))*g v := by
    rw [curvature_reflect]
    unfold g
    rw [show ∀ a b c : ℝ, a*b + -a*c = a*(b-c) by intros; ring,Real.sin_sub_sin,
      show (k*v+k*(1-v))/2 = k/2 by ring]
    ring
  rw [unit_interval_fold_integrable (curvature_sine_intervalIntegrable k)]
  change |∫ v in (0 : ℝ)..(1/2), profileCurvature v*Real.sin (k*v)+profileCurvature (1-v)*Real.sin (k*(1-v))| ≤ _
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,abs_mul,abs_mul,curvatureMass_eq_twice_half]
  have h : |∫ v in (0 : ℝ)..(1/2 : ℝ), g v| ≤ ∫ v in (0 : ℝ)..(1/2 : ℝ), |profileCurvature v| := by
    apply (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans
    apply intervalIntegral.integral_mono_on (by norm_num) hg.abs hi.abs
    intro v _
    unfold g
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  rw [abs_of_pos (by norm_num : (0 : ℝ)<2)]
  nlinarith [mul_le_mul_of_nonneg_left h (abs_nonneg (Real.cos (k/2)))]

theorem mixed_phase {l : ℝ} (hl : 0 < l) : mixedEnergy l ≤ 1/2-1/(2*Real.pi^2*l)+
    (|Real.cos (Real.pi*l)| *curvatureMass)/(4*Real.pi^3*l^2) := by
  rw [mixedEnergy_second_identity hl]
  have h := (le_abs_self _).trans (curvature_sine_phase (2*Real.pi*l))
  rw [show 2*Real.pi*l/2 = Real.pi*l by ring] at h
  linarith [div_le_div_of_nonneg_right h (by positivity : 0 ≤ 4*Real.pi^3*l^2),
    (signPrimitive_mem_Icc_nonneg hl.le).2]

end TwinBrunSieve.Certificate65
