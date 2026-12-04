import Pass58SquareVariation

namespace TwinBrunSieve.Certificate58
open Set MeasureTheory Filter Topology
open Certificate48 Certificate49 Certificate50 Certificate51 Certificate53 Certificate54 Certificate55 Certificate56 Certificate57

theorem real_rpow_neg_three (v : ℝ) : v^(-3 : ℝ) = 1/v^3 := by
  rw [show (-3 : ℝ) = ((-3 : ℤ) : ℝ) by norm_num,Real.rpow_intCast]
  norm_num [zpow_neg,one_div]
  rfl

theorem inverse_cube_tail_integrable : IntegrableOn (fun v : ℝ => 1/v^3) (Ioi 1) := by
  have h := integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)
  simpa only [real_rpow_neg_three] using h

theorem inverse_square_cosine_integrable (k : ℝ) :
    IntegrableOn (fun v : ℝ => (1/v^2)*Real.cos (k*v)) (Ioi 1) := by
  have h := inverse_square_tail_integrable.bdd_mul' (f := fun v : ℝ => Real.cos (k*v))
    (Continuous.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall (fun v => by simpa using Real.abs_cos_le_one (k*v)))
  simpa only [mul_comm] using h

theorem inverse_cube_sine_integrable (k : ℝ) :
    IntegrableOn (fun v : ℝ => (1/v^3)*Real.sin (k*v)) (Ioi 1) := by
  have h := inverse_cube_tail_integrable.bdd_mul' (f := fun v : ℝ => Real.sin (k*v))
    (Continuous.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall (fun v => by simpa using Real.abs_sin_le_one (k*v)))
  simpa only [mul_comm] using h

theorem sine_inverse_square_tendsto_zero (k : ℝ) :
    Tendsto (fun v : ℝ => Real.sin (k*v)/v^2) atTop (𝓝 0) := by
  have hb (v : ℝ) : |Real.sin (k*v)/v^2| ≤ 1/v^2 := by
    rw [abs_div,abs_of_nonneg (sq_nonneg v)]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (sq_nonneg v)
  have hlo : Tendsto (fun v : ℝ => -(1/v^2)) atTop (𝓝 0) := by
    simpa using (inverse_square_length_tendsto_zero 1).neg
  exact hlo.squeeze' (inverse_square_length_tendsto_zero 1)
    (Eventually.of_forall (fun v => (abs_le.mp (hb v)).1))
    (Eventually.of_forall (fun v => (abs_le.mp (hb v)).2))

theorem inverse_square_cosine_identity (k : ℝ) :
    k*(∫ v in Ioi (1 : ℝ), (1/v^2)*Real.cos (k*v)) =
      -Real.sin k+2*(∫ v in Ioi (1 : ℝ), (1/v^3)*Real.sin (k*v)) := by
  have hd (v : ℝ) (hv : v ∈ Ici (1 : ℝ)) :
      HasDerivAt (fun u : ℝ => Real.sin (k*u)/u^2)
        (k*((1/v^2)*Real.cos (k*v))-2*((1/v^3)*Real.sin (k*v))) v := by
    have hn : v ≠ 0 := ne_of_gt (by have hh : 1 ≤ v := hv; linarith : 0 < v)
    convert (((hasDerivAt_id v).const_mul k).sin).div ((hasDerivAt_id v).pow 2) (pow_ne_zero 2 hn) using 1
    dsimp only [id_eq]
    field_simp
    <;> ring
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd
    (((inverse_square_cosine_integrable k).const_mul k).sub ((inverse_cube_sine_integrable k).const_mul 2))
    (sine_inverse_square_tendsto_zero k)
  rw [integral_sub ((inverse_square_cosine_integrable k).const_mul k)
    ((inverse_cube_sine_integrable k).const_mul 2),integral_const_mul,integral_const_mul] at h
  simp only [mul_one,one_pow,div_one,zero_sub] at h
  linarith

end TwinBrunSieve.Certificate58
