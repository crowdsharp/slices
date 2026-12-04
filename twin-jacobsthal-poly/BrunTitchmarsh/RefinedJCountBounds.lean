import BrunTitchmarsh.JHalfMassRefinement

/-! Explicit weighted-count bounds using the smaller J convolution mass. -/
namespace BrunTitchmarsh
set_option Elab.async false

/-- A rational squarefree-density lower bound and a mass upper bound give a
convenient all-real J-count coefficient. -/
theorem jCount_refined_error_of_bounds {M : ℕ} (hM : M ≠ 0) {a V K : ℝ}
    (ha : a ≤ squarefreeDensity M)
    (hA : squarefreeDensity M ≤ 1/2)
    (hV : convolutionHalfMass M ≤ V)
    (hQ : ∀ X : ℝ, 1 ≤ X →
      |squarefreeCount M X-squarefreeDensity M*X| ≤ (1-squarefreeDensity M)*Real.sqrt X)
    (hK : (1-a)*((V+1)/2) ≤ K) {X : ℝ} (hX : 0 ≤ X) :
    |jCount M X-density M*X| ≤ K*Real.sqrt X := by
  have h := jCount_error_density_refined hM hQ hX
  rw [max_eq_left (by linarith)] at h
  have hm : 0 ≤ (convolutionHalfMass M+1)/2 := by
    have := convolutionHalfMass_nonneg M
    positivity
  have hc := mul_le_mul (show 1-squarefreeDensity M ≤ 1-a by linarith)
    (show (convolutionHalfMass M+1)/2 ≤ (V+1)/2 by linarith) hm (by linarith : 0 ≤ 1-a)
  have he := mul_le_mul_of_nonneg_right (hc.trans hK) (Real.sqrt_nonneg X)
  nlinarith

theorem jCount_2_refined_error {X : ℝ} (hX : 0 ≤ X) :
    |jCount 2 X-density 2*X| ≤ (26519/12500 : ℝ)*Real.sqrt X := by
  exact jCount_refined_error_of_bounds (by norm_num : (2 : ℕ) ≠ 0)
    (a := 40528/100000) (V := 6134491/1000000)
    squarefreeDensity_2_bounds.1
    (by linarith [squarefreeDensity_2_bounds.2]) convolutionHalfMass_2_sharp_le
    (fun _ ht => squarefreeCount_2_error_optimal ht) (by norm_num) hX

theorem jCount_6_refined_error {X : ℝ} (hX : 0 ≤ X) :
    |jCount 6 X-density 6*X| ≤ (25007/20000 : ℝ)*Real.sqrt X := by
  exact jCount_refined_error_of_bounds (by norm_num : (6 : ℕ) ≠ 0)
    (a := 30396/100000) (V := 2592739/1000000)
    squarefreeDensity_6_bounds.1
    (by linarith [squarefreeDensity_6_bounds.2]) convolutionHalfMass_6_sharp_le
    (fun _ ht => squarefreeCount_6_error_optimal ht) (by norm_num) hX

theorem jCount_30_refined_error {X : ℝ} (hX : 0 ≤ X) :
    |jCount 30 X-density 30*X| ≤ (6641/6250 : ℝ)*Real.sqrt X := by
  exact jCount_refined_error_of_bounds (by norm_num : (30 : ℕ) ≠ 0)
    (a := 25330/100000) (V := 230751/125000)
    squarefreeDensity_30_bounds.1
    (by linarith [squarefreeDensity_30_bounds.2]) convolutionHalfMass_30_sharp_le
    (fun _ ht => squarefreeCount_30_error_optimal ht) (by norm_num) hX

theorem jCount_210_refined_error {X : ℝ} (hX : 0 ≤ X) :
    |jCount 210 X-density 210*X| ≤ (98661/100000 : ℝ)*Real.sqrt X := by
  exact jCount_refined_error_of_bounds (by norm_num : (210 : ℕ) ≠ 0)
    (a := 1-19459/25000) (V := 175/114)
    (by linarith [squarefree_210_kappa_lt])
    (by linarith [squarefreeDensity_210_bounds.2]) convolutionHalfMass_210_le
    (fun _ ht => squarefreeCount_210_error_optimal ht) (by norm_num) hX

theorem jCount_2310_refined_error {X : ℝ} (hX : 0 ≤ X) :
    |jCount 2310 X-density 2310*X| ≤ (48071/50000 : ℝ)*Real.sqrt X := by
  exact jCount_refined_error_of_bounds (by norm_num : (2310 : ℕ) ≠ 0)
    (a := 20317/100000) (V := 14131/10000)
    squarefreeDensity_2310_bounds.1
    (by linarith [squarefreeDensity_2310_bounds.2]) convolutionHalfMass_2310_sharp_le
    (fun _ ht => squarefreeCount_2310_error_optimal ht) (by norm_num) hX

theorem jCount_30030_refined_error {X : ℝ} (hX : 0 ≤ X) :
    |jCount 30030 X-density 30030*X| ≤ (5903/6250 : ℝ)*Real.sqrt X := by
  exact jCount_refined_error_of_bounds (by norm_num : (30030 : ℕ) ≠ 0)
    (a := 18865/100000) (V := 132815/100000)
    squarefreeDensity_30030_bounds.1
    (by linarith [squarefreeDensity_30030_bounds.2]) convolutionHalfMass_30030_sharp_le
    (fun _ ht => squarefreeCount_30030_error_optimal ht) (by norm_num) hX

end BrunTitchmarsh
