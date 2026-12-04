import TwinJacobsthal.D6SharpError

open scoped BigOperators
namespace TwinJacobsthal
noncomputable section

theorem qContour_D6_hasSum {x : ℝ} (_hx : 0<x) :
    HasSum (fun n : ℕ => qContourCorrection n*D6 (x/(n:ℝ))) (Q6 x) := by
  rw [Q6_convolution]
  apply hasSum_sum_of_ne_finset_zero
  intro n hn
  by_cases hn0 : n=0
  · simp [hn0]
  have hnp : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hnx : x≤(n:ℝ) := by
    by_contra h
    exact hn (mem_contourBelow.mpr ⟨Nat.pos_of_ne_zero hn0,lt_of_not_ge h⟩)
  have h : D6 (x/(n:ℝ))=0 := contourSum_eq_zero_of_le_one _ ((div_le_one hnp).mpr hnx)
  rw [h, mul_zero]

theorem qContour_D6LogMain_hasSum {x : ℝ} (hx : 0<x) :
    HasSum (fun n : ℕ => qContourCorrection n*D6LogMain (x/(n:ℝ))) (Q6MainPolynomial x) := by
  have hs := kernelPolynomial_integrand_summable qContourNormalized qContourNormalized_zero
    qContourNormalized_quarter_summable 0 (1/9) (2*sixWheelEulerConstant/3-1/9) hx
  have h := hs.hasSum.mul_left x
  rw [← kernelPolynomialMain_eq_tsum qContourNormalized qContourNormalized_zero
    qContourNormalized_quarter_summable 0 (1/9) (2*sixWheelEulerConstant/3-1/9) hx,
    ← Q6MainPolynomial_eq_moments] at h
  convert h using 1
  funext n
  unfold qContourNormalized D6LogMain contourLogPolynomial
  ring

/-- Including the zero-valued terms beyond the cutoff keeps the two errors on disjoint support. -/
theorem Q6_global_error_hasSum {x : ℝ} (hx : 0<x) :
    HasSum (fun n : ℕ => qContourCorrection n*(D6 (x/(n:ℝ))-D6LogMain (x/(n:ℝ))))
      (Q6 x-Q6MainPolynomial x) := by
  simpa only [mul_sub] using (qContour_D6_hasSum hx).sub (qContour_D6LogMain_hasSum hx)

theorem Q6_global_error_term_bound {x : ℝ} (hx : 0<x) (n : ℕ) :
    |qContourCorrection n*(D6 (x/(n:ℝ))-D6LogMain (x/(n:ℝ)))|≤
      ((5/4)*x^(3/4:ℝ))*kernelAbsWeight qContourCorrection (-(3/4)) n := by
  by_cases hn : n=0
  · simp [hn, kernelAbsWeight]
  have hn0 : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [abs_mul]
  calc
    _ ≤ |qContourCorrection n| *((5/4)*(x/(n:ℝ))^(3/4:ℝ)) :=
      mul_le_mul_of_nonneg_left (D6_log_error_positive (div_pos hx hn0)) (abs_nonneg _)
    _ = _ := by
      rw [Real.div_rpow hx.le hn0.le, kernelAbsWeight, Real.rpow_neg hn0.le]
      ring

/-- A uniform error bound using one weighted mass, with no separately added tail constant. -/
theorem Q6_polynomial_error_five_fourths {x : ℝ} (hx : 0<x) :
    |Q6 x-Q6MainPolynomial x|≤(5/4)*qContourWeightedMass*x^(3/4:ℝ) := by
  have hs := Q6_global_error_hasSum hx
  rw [← hs.tsum_eq]
  calc
    _ ≤ ∑' n : ℕ, ‖qContourCorrection n*(D6 (x/(n:ℝ))-D6LogMain (x/(n:ℝ)))‖ := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs.summable.norm
    _ ≤ ∑' n : ℕ, ((5/4)*x^(3/4:ℝ))*kernelAbsWeight qContourCorrection (-(3/4)) n := by
      apply hs.summable.norm.tsum_le_tsum _ (qContourCorrection_weighted_summable.mul_left _)
      intro n
      simpa only [Real.norm_eq_abs] using Q6_global_error_term_bound hx n
    _ = _ := by rw [tsum_mul_left]; unfold qContourWeightedMass; ring

end
end TwinJacobsthal
