import JacobsthalFormal.SmoothedMangoldtRelativeErrorV224

/-! Explicit linear and quadratic growth constants for the contour bounds
at exponential heights. All constants below are fixed numerical expressions. -/
set_option autoImplicit false
namespace JacobsthalFormal
noncomputable section

def zetaContourLogConstant : ℝ := Real.log 122+2

def zetaContourLinearConstant : ℝ :=
  1+zetaLocalRemainderCoefficient*zetaContourLogConstant

def zetaContourQuadraticConstant : ℝ :=
  (4000*zetaContourLinearConstant+4)*zetaContourLogConstant/Real.log (6/5)+
    1216*zetaContourLogConstant

theorem zetaContourLogConstant_pos : 0 < zetaContourLogConstant := by
  have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 122)
  unfold zetaContourLogConstant
  linarith

theorem zetaContourLinearConstant_ge_one : 1 ≤ zetaContourLinearConstant := by
  have := mul_nonneg zetaLocalRemainderCoefficient_pos.le zetaContourLogConstant_pos.le
  unfold zetaContourLinearConstant
  linarith

theorem zetaContourQuadraticConstant_pos : 0 < zetaContourQuadraticConstant := by
  have := zetaContourLinearConstant_ge_one
  have := zetaContourLogConstant_pos
  have hd : 0 < Real.log (6/5:ℝ) := Real.log_pos (by norm_num)
  unfold zetaContourQuadraticConstant
  positivity

/-- The logarithmic height scale is at most a fixed constant times u. -/
theorem zetaContour_log_exp_bound {u : ℝ} (hu : 1 ≤ u) :
    Real.log (2*(1+3*(|Real.exp u|+3)*(|Real.exp u|+4))) ≤ zetaContourLogConstant*u := by
  have hT : 1 ≤ Real.exp u := Real.one_le_exp (by linarith)
  have hT2 : Real.exp u ≤ (Real.exp u)^2 := by nlinarith [sq_nonneg (Real.exp u-1)]
  have hp : 2*(1+3*(|Real.exp u|+3)*(|Real.exp u|+4)) ≤ 122*(Real.exp u)^2 := by
    rw [abs_of_pos (Real.exp_pos u)]
    nlinarith
  have h := Real.log_le_log (by positivity :
    (0:ℝ) < 2*(1+3*(|Real.exp u|+3)*(|Real.exp u|+4))) hp
  rw [Real.log_mul (by norm_num) (pow_ne_zero _ (Real.exp_ne_zero _)),
    Real.log_pow, Real.log_exp] at h
  have hn := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 122)
  have hm := mul_le_mul_of_nonneg_left hu hn
  unfold zetaContourLogConstant
  norm_num at h
  rw [abs_of_pos (Real.exp_pos u)]
  nlinarith

/-- The actual zero-free-strip budget has explicit linear growth in log height. -/
theorem zetaLocalErrorBudget_exp_bound {u : ℝ} (hu : 1 ≤ u) :
    zetaLocalErrorBudget (Real.exp u) ≤ zetaContourLinearConstant*u := by
  have h := mul_le_mul_of_nonneg_left (zetaContour_log_exp_bound hu)
    zetaLocalRemainderCoefficient_pos.le
  unfold zetaLocalErrorBudget zetaContourLinearConstant
  nlinarith

/-- The actual logarithmic-derivative contour bound has quadratic growth. -/
theorem zetaContourBound_exp_bound {u : ℝ} (hu : 1 ≤ u) :
    zetaContourBound (Real.exp u) ≤ zetaContourQuadraticConstant*u^2 := by
  let L : ℝ := Real.log (2*(1+3*(|Real.exp u|+3)*(|Real.exp u|+4)))
  have hL : L ≤ zetaContourLogConstant*u := zetaContour_log_exp_bound hu
  have hLn : 0 ≤ L := (zetaLocalLogScale_pos (Real.exp u)).le
  have hA := zetaLocalErrorBudget_exp_bound hu
  have hCn := zetaContourLinearConstant_ge_one
  have hBn := zetaContourLogConstant_pos
  have hd : 0 < Real.log (6/5:ℝ) := Real.log_pos (by norm_num)
  have h1 : 4000*zetaLocalErrorBudget (Real.exp u)+4 ≤
      (4000*zetaContourLinearConstant+4)*u := by nlinarith
  have h2 : L/Real.log (6/5) ≤ zetaContourLogConstant*u/Real.log (6/5) :=
    div_le_div_of_nonneg_right hL hd.le
  have hm := mul_le_mul h1 h2 (div_nonneg hLn hd.le)
    (by positivity : 0 ≤ (4000*zetaContourLinearConstant+4)*u)
  have hu2 : u ≤ u^2 := by nlinarith [sq_nonneg (u-1)]
  have h3 := mul_le_mul_of_nonneg_left hu2 (show 0 ≤ 1216*zetaContourLogConstant by positivity)
  have h4 := mul_le_mul_of_nonneg_left hL (show (0:ℝ) ≤ 1216 by norm_num)
  change (4000*zetaLocalErrorBudget (Real.exp u)+4)*(L/Real.log (6/5))+1216*L ≤ _
  calc
    _ ≤ (4000*zetaContourLinearConstant+4)*u*(zetaContourLogConstant*u/Real.log (6/5))+
        1216*zetaContourLogConstant*u^2 := add_le_add hm (by nlinarith [h3,h4])
    _ = _ := by unfold zetaContourQuadraticConstant; ring

end
end JacobsthalFormal
