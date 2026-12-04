import BrunTitchmarsh.SmallWheelSquarefreeBounds

/-! The remaining populated Upsilon error entries of the wheel table,
proved with stronger coefficients. The weighted counts get the same errors. -/
namespace BrunTitchmarsh
set_option Elab.async false

theorem squarefree_mass_error_2_le :
    (1-squarefreeDensity 2)*convolutionHalfMass 2 ≤ (36484/10000 : ℝ) := by
  have h := mul_le_mul
    (show 1-squarefreeDensity 2 ≤ (59472/100000 : ℝ) by linarith [squarefreeDensity_2_bounds.1])
    convolutionHalfMass_2_sharp_le (convolutionHalfMass_nonneg 2) (by norm_num)
  norm_num at h
  linarith

theorem upsilonSum_2_explicit_bound {W : ℝ} (hW : 0 ≤ W) :
    |upsilonSum 2 W-upsilonDensity 2*W| ≤ (36484/10000 : ℝ)*Real.sqrt W := by
  have h := upsilonSum_error_bound_density (by norm_num : (2 : ℕ) ≠ 0)
    (fun _ hX => squarefreeCount_2_error_optimal hX) hW
  rw [max_eq_left (by linarith [squarefreeDensity_2_bounds.2])] at h
  have hK := mul_le_mul_of_nonneg_right squarefree_mass_error_2_le (Real.sqrt_nonneg W)
  nlinarith

theorem upsilonSum_2_error_manuscript {W : ℝ} (hW : 0 ≤ W) :
    |upsilonSum 2 W-upsilonDensity 2*W| ≤ (36556/10000 : ℝ)*Real.sqrt W :=
  (upsilonSum_2_explicit_bound hW).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg W))

theorem jCount_2_explicit_error {X : ℝ} (hX : 0 ≤ X) :
    |jCount 2 X-density 2*X| ≤ (36484/10000 : ℝ)*Real.sqrt X := by
  have h := jCount_error_density (by norm_num : (2 : ℕ) ≠ 0)
    (fun _ ht => squarefreeCount_2_error_optimal ht) hX
  rw [max_eq_left (by linarith [squarefreeDensity_2_bounds.2])] at h
  have hK := mul_le_mul_of_nonneg_right squarefree_mass_error_2_le (Real.sqrt_nonneg X)
  nlinarith

theorem squarefree_mass_error_6_le :
    (1-squarefreeDensity 6)*convolutionHalfMass 6 ≤ (18047/10000 : ℝ) := by
  have h := mul_le_mul
    (show 1-squarefreeDensity 6 ≤ (69604/100000 : ℝ) by linarith [squarefreeDensity_6_bounds.1])
    convolutionHalfMass_6_sharp_le (convolutionHalfMass_nonneg 6) (by norm_num)
  norm_num at h
  linarith

theorem upsilonSum_6_explicit_bound {W : ℝ} (hW : 0 ≤ W) :
    |upsilonSum 6 W-upsilonDensity 6*W| ≤ (18047/10000 : ℝ)*Real.sqrt W := by
  have h := upsilonSum_error_bound_density (by norm_num : (6 : ℕ) ≠ 0)
    (fun _ hX => squarefreeCount_6_error_optimal hX) hW
  rw [max_eq_left (by linarith [squarefreeDensity_6_bounds.2])] at h
  have hK := mul_le_mul_of_nonneg_right squarefree_mass_error_6_le (Real.sqrt_nonneg W)
  nlinarith

theorem upsilonSum_6_error_manuscript {W : ℝ} (hW : 0 ≤ W) :
    |upsilonSum 6 W-upsilonDensity 6*W| ≤ (18083/10000 : ℝ)*Real.sqrt W :=
  (upsilonSum_6_explicit_bound hW).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg W))

theorem jCount_6_explicit_error {X : ℝ} (hX : 0 ≤ X) :
    |jCount 6 X-density 6*X| ≤ (18047/10000 : ℝ)*Real.sqrt X := by
  have h := jCount_error_density (by norm_num : (6 : ℕ) ≠ 0)
    (fun _ ht => squarefreeCount_6_error_optimal ht) hX
  rw [max_eq_left (by linarith [squarefreeDensity_6_bounds.2])] at h
  have hK := mul_le_mul_of_nonneg_right squarefree_mass_error_6_le (Real.sqrt_nonneg X)
  nlinarith

theorem squarefree_mass_error_30_le :
    (1-squarefreeDensity 30)*convolutionHalfMass 30 ≤ (13785/10000 : ℝ) := by
  have h := mul_le_mul
    (show 1-squarefreeDensity 30 ≤ (74670/100000 : ℝ) by linarith [squarefreeDensity_30_bounds.1])
    convolutionHalfMass_30_sharp_le (convolutionHalfMass_nonneg 30) (by norm_num)
  norm_num at h
  linarith

theorem upsilonSum_30_explicit_bound {W : ℝ} (hW : 0 ≤ W) :
    |upsilonSum 30 W-upsilonDensity 30*W| ≤ (13785/10000 : ℝ)*Real.sqrt W := by
  have h := upsilonSum_error_bound_density (by norm_num : (30 : ℕ) ≠ 0)
    (fun _ hX => squarefreeCount_30_error_optimal hX) hW
  rw [max_eq_left (by linarith [squarefreeDensity_30_bounds.2])] at h
  have hK := mul_le_mul_of_nonneg_right squarefree_mass_error_30_le (Real.sqrt_nonneg W)
  nlinarith

theorem upsilonSum_30_error_manuscript {W : ℝ} (hW : 0 ≤ W) :
    |upsilonSum 30 W-upsilonDensity 30*W| ≤ (13812/10000 : ℝ)*Real.sqrt W :=
  (upsilonSum_30_explicit_bound hW).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg W))

theorem jCount_30_explicit_error {X : ℝ} (hX : 0 ≤ X) :
    |jCount 30 X-density 30*X| ≤ (13785/10000 : ℝ)*Real.sqrt X := by
  have h := jCount_error_density (by norm_num : (30 : ℕ) ≠ 0)
    (fun _ ht => squarefreeCount_30_error_optimal ht) hX
  rw [max_eq_left (by linarith [squarefreeDensity_30_bounds.2])] at h
  have hK := mul_le_mul_of_nonneg_right squarefree_mass_error_30_le (Real.sqrt_nonneg X)
  nlinarith

end BrunTitchmarsh
