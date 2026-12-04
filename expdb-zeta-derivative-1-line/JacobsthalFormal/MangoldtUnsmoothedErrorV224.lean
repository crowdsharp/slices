import JacobsthalFormal.MangoldtFiniteDifferencesV224

/-! Explicit unsmoothed Mangoldt error bounds obtained from the actual
smoothed estimate at three nearby points. -/
set_option autoImplicit false
namespace JacobsthalFormal
noncomputable section

/-- The error in the integrated finite sum, with its quadratic main term. -/
theorem integratedMangoldtSum_error {x : ℝ} (hx : Real.exp 1 ≤ x) :
    |integratedMangoldtSum x-x^2/2| ≤ x^2*smoothedMangoldtDecayBound x := by
  have hx0 : 0 < x := (Real.exp_pos 1).trans_le hx
  have he : integratedMangoldtSum x-x^2/2 = x^2*(smoothedMangoldtSum x/x-1/2) := by
    rw [integratedMangoldtSum_eq_mul_smoothed hx0]
    field_simp
    ring
  rw [he, abs_mul, abs_of_nonneg (sq_nonneg x)]
  exact mul_le_mul_of_nonneg_left (smoothedMangoldtSum_decay_bound hx) (sq_nonneg x)

/-- Separate lower and upper unsmoothed estimates, retaining nearby errors. -/
theorem mangoldtSummatory_unsmoothed_bounds {x h : ℝ}
    (hh : 0 < h) (hx : Real.exp 1 ≤ x-h) :
    x-h/2-(x^2*smoothedMangoldtDecayBound x+(x-h)^2*smoothedMangoldtDecayBound (x-h))/h ≤
        mangoldtSummatory x ∧
    mangoldtSummatory x ≤ x+h/2+
      ((x+h)^2*smoothedMangoldtDecayBound (x+h)+x^2*smoothedMangoldtDecayBound x)/h := by
  have hx0 : 0 < x-h := (Real.exp_pos 1).trans_le hx
  have hxe : Real.exp 1 ≤ x := by linarith
  have hxpe : Real.exp 1 ≤ x+h := by linarith
  have hsec := mangoldtSummatory_secant_bounds hh (by linarith : h < x)
  have hsL := (div_le_iff₀ hh).mp hsec.1
  have hsU := (le_div_iff₀ hh).mp hsec.2
  have he0 := abs_le.mp (integratedMangoldtSum_error hxe)
  have heL := abs_le.mp (integratedMangoldtSum_error hx)
  have heU := abs_le.mp (integratedMangoldtSum_error hxpe)
  constructor
  · have he : x-h/2-(x^2*smoothedMangoldtDecayBound x+
        (x-h)^2*smoothedMangoldtDecayBound (x-h))/h =
        (h*x-h^2/2-(x^2*smoothedMangoldtDecayBound x+
          (x-h)^2*smoothedMangoldtDecayBound (x-h)))/h := by
      field_simp
      ring
    rw [he]
    apply (div_le_iff₀ hh).mpr
    nlinarith only [hsL, he0.1, heL.2]
  · have he : x+h/2+((x+h)^2*smoothedMangoldtDecayBound (x+h)+x^2*smoothedMangoldtDecayBound x)/h =
        (h*x+h^2/2+((x+h)^2*smoothedMangoldtDecayBound (x+h)+x^2*smoothedMangoldtDecayBound x))/h := by
      field_simp
      ring
    rw [he]
    apply (le_div_iff₀ hh).mpr
    nlinarith only [hsU, heU.2, he0.1]

/-- An explicit two-parameter error for the actual unsmoothed sum. -/
def mangoldtUnsmoothingError (x h : ℝ) : ℝ :=
  h/(2*x)+((x-h)^2*smoothedMangoldtDecayBound (x-h)+
    2*x^2*smoothedMangoldtDecayBound x+(x+h)^2*smoothedMangoldtDecayBound (x+h))/(h*x)

/-- No assumed prime-sum estimate occurs in this quantitative unsmoothing result. -/
theorem mangoldtSummatory_relative_error {x h : ℝ}
    (hh : 0 < h) (hx : Real.exp 1 ≤ x-h) :
    |mangoldtSummatory x/x-1| ≤ mangoldtUnsmoothingError x h := by
  have hx0 : 0 < x := by have := (Real.exp_pos 1).trans_le hx; linarith
  let L := x^2*smoothedMangoldtDecayBound x+(x-h)^2*smoothedMangoldtDecayBound (x-h)
  let U := (x+h)^2*smoothedMangoldtDecayBound (x+h)+x^2*smoothedMangoldtDecayBound x
  have hLn : 0 ≤ L := add_nonneg
    (mul_nonneg (sq_nonneg _) (smoothedMangoldtDecayBound_nonneg _))
    (mul_nonneg (sq_nonneg _) (smoothedMangoldtDecayBound_nonneg _))
  have hUn : 0 ≤ U := add_nonneg
    (mul_nonneg (sq_nonneg _) (smoothedMangoldtDecayBound_nonneg _))
    (mul_nonneg (sq_nonneg _) (smoothedMangoldtDecayBound_nonneg _))
  have hb := mangoldtSummatory_unsmoothed_bounds hh hx
  change x-h/2-L/h ≤ mangoldtSummatory x ∧ mangoldtSummatory x ≤ x+h/2+U/h at hb
  have hL := div_le_div_of_nonneg_right (show L ≤ L+U by linarith) hh.le
  have hU := div_le_div_of_nonneg_right (show U ≤ L+U by linarith) hh.le
  have ha : |mangoldtSummatory x-x| ≤ h/2+(L+U)/h := by
    apply abs_le.mpr
    constructor <;> linarith [hb.1, hb.2]
  have he : mangoldtSummatory x/x-1 = (mangoldtSummatory x-x)/x := by
    apply (eq_div_iff (ne_of_gt hx0)).mpr
    rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hx0)]
    ring
  rw [he, abs_div, abs_of_pos hx0]
  exact (div_le_div_of_nonneg_right ha hx0.le).trans_eq (by
    dsimp [mangoldtUnsmoothingError, L, U]
    field_simp
    ring)

end
end JacobsthalFormal
