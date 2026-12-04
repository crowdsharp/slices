import Pass59FullVariation

namespace TwinBrunSieve.Certificate60
open Set MeasureTheory Filter Topology
open Certificate48 Certificate49 Certificate50 Certificate51 Certificate53 Certificate54 Certificate55 Certificate56 Certificate57 Certificate58 Certificate59

theorem real_rpow_neg_four (v : ℝ) : v^(-4 : ℝ) = 1/v^4 := by
  rw [show (-4 : ℝ) = ((-4 : ℤ) : ℝ) by norm_num,Real.rpow_intCast]
  norm_num [zpow_neg,one_div]
  rfl

theorem inverse_fourth_tail_integrable : IntegrableOn (fun v : ℝ => 1/v^4) (Ioi 1) := by
  have h := integrableOn_Ioi_rpow_of_lt (by norm_num : (-4 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)
  simpa only [real_rpow_neg_four] using h

theorem inverse_fourth_tail_integral : (∫ v in Ioi (1 : ℝ), 1/v^4) = 1/3 := by
  have h := integral_Ioi_rpow_of_lt (by norm_num : (-4 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)
  norm_num [real_rpow_neg_four] at h ⊢
  exact h

theorem inverse_fourth_cosine_integrable (k : ℝ) :
    IntegrableOn (fun v : ℝ => (1/v^4)*Real.cos (k*v)) (Ioi 1) := by
  have h := inverse_fourth_tail_integrable.bdd_mul' (f := fun v : ℝ => Real.cos (k*v))
    (Continuous.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall (fun v => by simpa using Real.abs_cos_le_one (k*v)))
  simpa only [mul_comm] using h

theorem cosine_inverse_cube_tendsto_zero (k : ℝ) :
    Tendsto (fun v : ℝ => Real.cos (k*v)/v^3) atTop (𝓝 0) := by
  have ht : Tendsto (fun v : ℝ => 1/v^3) atTop (𝓝 0) :=
    Tendsto.const_div_atTop (tendsto_pow_atTop (by norm_num : 3 ≠ 0)) 1
  have hb : ∀ᶠ v : ℝ in atTop, |Real.cos (k*v)/v^3| ≤ 1/v^3 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with v hv
    rw [abs_div,abs_of_pos (pow_pos hv 3)]
    exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (pow_nonneg hv.le 3)
  have hlo : Tendsto (fun v : ℝ => -(1/v^3)) atTop (𝓝 0) := by simpa using ht.neg
  exact hlo.squeeze' ht (hb.mono (fun v h => (abs_le.mp h).1)) (hb.mono (fun v h => (abs_le.mp h).2))

/-- One further integration by parts is needed only on the smooth infinite tail. -/
theorem inverse_cube_sine_identity (k : ℝ) :
    k*(∫ v in Ioi (1 : ℝ), (1/v^3)*Real.sin (k*v)) =
      Real.cos k-3*(∫ v in Ioi (1 : ℝ), (1/v^4)*Real.cos (k*v)) := by
  have hd (v : ℝ) (hv : v ∈ Ici (1 : ℝ)) :
      HasDerivAt (fun u : ℝ => Real.cos (k*u)/u^3)
        ((-k)*((1/v^3)*Real.sin (k*v))-3*((1/v^4)*Real.cos (k*v))) v := by
    have hn : v ≠ 0 := ne_of_gt (by have hh : 1 ≤ v := hv; linarith : 0 < v)
    convert (((hasDerivAt_id v).const_mul k).cos).div ((hasDerivAt_id v).pow 3) (pow_ne_zero 3 hn) using 1
    dsimp only [id_eq]
    field_simp
    <;> ring
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd
    (((inverse_cube_sine_integrable k).const_mul (-k)).sub ((inverse_fourth_cosine_integrable k).const_mul 3))
    (cosine_inverse_cube_tendsto_zero k)
  rw [integral_sub ((inverse_cube_sine_integrable k).const_mul (-k))
    ((inverse_fourth_cosine_integrable k).const_mul 3),integral_const_mul,integral_const_mul] at h
  simp only [mul_one,one_pow,div_one,zero_sub] at h
  linarith

theorem inverse_fourth_cosine_integral_abs_le (k : ℝ) :
    |∫ v in Ioi (1 : ℝ), (1/v^4)*Real.cos (k*v)| ≤ 1/3 := by
  calc
    _ ≤ ∫ v in Ioi (1 : ℝ), |(1/v^4)*Real.cos (k*v)| := abs_integral_le_integral_abs
    _ ≤ ∫ v in Ioi (1 : ℝ), 1/v^4 := by
      apply integral_mono_ae (inverse_fourth_cosine_integrable k).abs inverse_fourth_tail_integrable
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hv0 : 0 ≤ v := by have hh : 1 < v := hv; linarith
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1/v^4)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
    _ = 1/3 := inverse_fourth_tail_integral

end TwinBrunSieve.Certificate60
