import BrunTitchmarsh.LargeWheelSquarefreeBounds

/-! Stronger numerical Upsilon error constants for the two larger tabulated
wheels. The same constants also bound the weighted count behind J. -/
namespace BrunTitchmarsh

theorem squarefree_mass_error_2310_le :
    (1-squarefreeDensity 2310)*convolutionHalfMass 2310 ≤ (11261/10000 : ℝ) := by
  have h := mul_le_mul
    (show 1-squarefreeDensity 2310 ≤ (79683/100000 : ℝ) by linarith [squarefreeDensity_2310_bounds.1])
    convolutionHalfMass_2310_sharp_le (convolutionHalfMass_nonneg 2310) (by norm_num)
  norm_num at h
  linarith

theorem squarefree_mass_error_30030_le :
    (1-squarefreeDensity 30030)*convolutionHalfMass 30030 ≤ (1347/1250 : ℝ) := by
  have h := mul_le_mul
    (show 1-squarefreeDensity 30030 ≤ (81135/100000 : ℝ) by linarith [squarefreeDensity_30030_bounds.1])
    convolutionHalfMass_30030_sharp_le (convolutionHalfMass_nonneg 30030) (by norm_num)
  norm_num at h
  linarith

theorem upsilonSum_2310_explicit_bound {W : ℝ} (hW : 0 ≤ W) :
    |upsilonSum 2310 W-upsilonDensity 2310*W| ≤ (11261/10000 : ℝ)*Real.sqrt W := by
  have h := upsilonSum_error_bound_density (by norm_num : (2310 : ℕ) ≠ 0)
    (fun _ hX => squarefreeCount_2310_error_optimal hX) hW
  rw [max_eq_left (by linarith [squarefreeDensity_2310_bounds.2])] at h
  have hK := mul_le_mul_of_nonneg_right squarefree_mass_error_2310_le (Real.sqrt_nonneg W)
  nlinarith

theorem upsilonSum_30030_explicit_bound {W : ℝ} (hW : 0 ≤ W) :
    |upsilonSum 30030 W-upsilonDensity 30030*W| ≤ (1347/1250 : ℝ)*Real.sqrt W := by
  have h := upsilonSum_error_bound_density (by norm_num : (30030 : ℕ) ≠ 0)
    (fun _ hX => squarefreeCount_30030_error_optimal hX) hW
  rw [max_eq_left (by linarith [squarefreeDensity_30030_bounds.2])] at h
  have hK := mul_le_mul_of_nonneg_right squarefree_mass_error_30030_le (Real.sqrt_nonneg W)
  nlinarith

/-- The manuscript's printed 1.1283 entry follows from the stronger 1.1261. -/
theorem upsilonSum_2310_error_manuscript {W : ℝ} (hW : 0 ≤ W) :
    |upsilonSum 2310 W-upsilonDensity 2310*W| ≤ (11283/10000 : ℝ)*Real.sqrt W :=
  (upsilonSum_2310_explicit_bound hW).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg W))

/-- The manuscript's printed 1.0798 entry follows from the stronger 1.0776. -/
theorem upsilonSum_30030_error_manuscript {W : ℝ} (hW : 0 ≤ W) :
    |upsilonSum 30030 W-upsilonDensity 30030*W| ≤ (5399/5000 : ℝ)*Real.sqrt W :=
  (upsilonSum_30030_explicit_bound hW).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg W))

theorem jCount_2310_explicit_error {X : ℝ} (hX : 0 ≤ X) :
    |jCount 2310 X-density 2310*X| ≤ (11261/10000 : ℝ)*Real.sqrt X := by
  have h := jCount_error_density (by norm_num : (2310 : ℕ) ≠ 0)
    (fun _ ht => squarefreeCount_2310_error_optimal ht) hX
  rw [max_eq_left (by linarith [squarefreeDensity_2310_bounds.2])] at h
  have hK := mul_le_mul_of_nonneg_right squarefree_mass_error_2310_le (Real.sqrt_nonneg X)
  nlinarith

theorem jCount_30030_explicit_error {X : ℝ} (hX : 0 ≤ X) :
    |jCount 30030 X-density 30030*X| ≤ (1347/1250 : ℝ)*Real.sqrt X := by
  have h := jCount_error_density (by norm_num : (30030 : ℕ) ≠ 0)
    (fun _ ht => squarefreeCount_30030_error_optimal ht) hX
  rw [max_eq_left (by linarith [squarefreeDensity_30030_bounds.2])] at h
  have hK := mul_le_mul_of_nonneg_right squarefree_mass_error_30030_le (Real.sqrt_nonneg X)
  nlinarith

end BrunTitchmarsh
