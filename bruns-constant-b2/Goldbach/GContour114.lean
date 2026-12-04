import Goldbach.T6Global114

open scoped BigOperators
namespace Goldbach.CubicJ0Tail
open TwinJacobsthal
noncomputable section

theorem gContour_T6_hasSum {x : ℝ} (_hx : 0<x) :
    HasSum (fun n : ℕ => gContourCorrection n*T6 (x/(n:ℝ))) (G2 x) := by
  rw [G2_convolution]
  apply hasSum_sum_of_ne_finset_zero
  intro n hn
  by_cases hn0 : n=0
  · simp [hn0]
  have hnp : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hnx : x≤(n:ℝ) := by
    by_contra h
    exact hn (mem_contourBelow.mpr ⟨Nat.pos_of_ne_zero hn0,lt_of_not_ge h⟩)
  have h : T6 (x/(n:ℝ))=0 := contourSum_eq_zero_of_le_one _ ((div_le_one hnp).mpr hnx)
  rw [h,mul_zero]

theorem gContour_T6LogMain_hasSum {x : ℝ} (hx : 0<x) :
    HasSum (fun n : ℕ => gContourCorrection n*(T6LogPolynomial (x/(n:ℝ))+T6EulerConstant))
      (G2MainPolynomial x) := by
  have h := (kernelPolynomial_integrand_summable gContourCorrection (by simp)
    gContourCorrection_weighted_summable (1/18) (2*sixWheelEulerConstant/3) T6EulerConstant hx).hasSum
  rw [← kernelPolynomialMain_eq_tsum gContourCorrection (by simp)
    gContourCorrection_weighted_summable (1/18) (2*sixWheelEulerConstant/3) T6EulerConstant hx,
    ← G2MainPolynomial_eq_moments] at h
  convert h using 1
  funext n
  unfold T6LogPolynomial contourLogPolynomial
  ring

/-- The finite convolution and its full polynomial are summed before taking absolute values. -/
theorem G2_global_error_hasSum {x : ℝ} (hx : 0<x) :
    HasSum (fun n : ℕ => gContourCorrection n*
      (T6 (x/(n:ℝ))-T6LogPolynomial (x/(n:ℝ))-T6EulerConstant))
      (G2 x-G2MainPolynomial x) := by
  convert (gContour_T6_hasSum hx).sub (gContour_T6LogMain_hasSum hx) using 1
  funext n; ring

theorem G2_global_error_term_bound {x : ℝ} (hx : 0<x) (n : ℕ) :
    |gContourCorrection n*(T6 (x/(n:ℝ))-T6LogPolynomial (x/(n:ℝ))-T6EulerConstant)|≤
      (2*x^(-(1/4:ℝ)))*kernelAbsWeight gContourCorrection (1/4) n := by
  by_cases hn : n=0
  · simp [hn,kernelAbsWeight]
  have hn0 : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [abs_mul]
  calc
    _ ≤ |gContourCorrection n| *(2*(x/(n:ℝ))^(-(1/4:ℝ))) :=
      mul_le_mul_of_nonneg_left (T6_log_error_positive_two (div_pos hx hn0)) (abs_nonneg _)
    _ = _ := by
      rw [Real.div_rpow hx.le hn0.le,Real.rpow_neg hn0.le,kernelAbsWeight]
      simp only [div_inv_eq_mul]
      ring

/-- Quarter-power G2 remainder with twice the weighted correction mass. -/
theorem G2_polynomial_error_two_mass {x : ℝ} (hx : 0<x) :
    |G2 x-G2MainPolynomial x|≤2*gContourWeightedMass*x^(-(1/4:ℝ)) := by
  have hs := G2_global_error_hasSum hx
  rw [← hs.tsum_eq]
  calc
    _ ≤ ∑' n : ℕ, ‖gContourCorrection n*(T6 (x/(n:ℝ))-T6LogPolynomial (x/(n:ℝ))-T6EulerConstant)‖ := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs.summable.norm
    _ ≤ ∑' n : ℕ, (2*x^(-(1/4:ℝ)))*kernelAbsWeight gContourCorrection (1/4) n := by
      apply hs.summable.norm.tsum_le_tsum _ (gContourCorrection_weighted_summable.mul_left _)
      intro n
      simpa only [Real.norm_eq_abs] using G2_global_error_term_bound hx n
    _ = _ := by rw [tsum_mul_left]; unfold gContourWeightedMass; ring

end
end Goldbach.CubicJ0Tail
