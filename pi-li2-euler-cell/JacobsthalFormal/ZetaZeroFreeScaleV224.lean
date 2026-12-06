import JacobsthalFormal.ZetaLocalRealBoundsV224

/-! A positive explicit logarithmic height scale for the zero-free strip. -/
set_option autoImplicit false
namespace JacobsthalFormal
noncomputable section

def zetaLocalErrorBudget (t : ℝ) : ℝ :=
  1+zetaLocalRemainderCoefficient*Real.log (2*(1+3*(|t|+3)*(|t|+4)))

theorem zetaLocalRemainderCoefficient_pos : 0 < zetaLocalRemainderCoefficient := by
  have h : 0 < Real.log (6/5:ℝ) := Real.log_pos (by norm_num)
  unfold zetaLocalRemainderCoefficient
  positivity

/-- The error budget is at least one at every real height. -/
theorem zetaLocalErrorBudget_ge_one (t : ℝ) : 1 ≤ zetaLocalErrorBudget t := by
  have h := mul_pos zetaLocalRemainderCoefficient_pos (zetaLocalLogScale_pos t)
  unfold zetaLocalErrorBudget
  linarith

/-- The height-zero budget is no larger than any other height's budget. -/
theorem zetaLocalErrorBudget_zero_le (t : ℝ) :
    zetaLocalErrorBudget 0 ≤ zetaLocalErrorBudget t := by
  have h := Real.log_le_log (by norm_num :
      (0:ℝ)<2*(1+3*(|0|+3)*(|0|+4)))
    (show 2*(1+3*(|0|+3)*(|0|+4)) ≤ 2*(1+3*(|t|+3)*(|t|+4)) by
      norm_num
      nlinarith [abs_nonneg t, sq_nonneg |t|])
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h
    zetaLocalRemainderCoefficient_pos.le)

/-- Doubling the height costs at most a factor two in this logarithmic budget. -/
theorem zetaLocalErrorBudget_double_le (t : ℝ) :
    zetaLocalErrorBudget (2*t) ≤ 2*zetaLocalErrorBudget t := by
  let m : ℝ := 1+3*(|t|+3)*(|t|+4)
  have hm : 2 ≤ m := by dsimp [m]; nlinarith [abs_nonneg t, sq_nonneg |t|]
  have hpoly : 1+3*(|2*t|+3)*(|2*t|+4) ≤ 4*m := by
    rw [abs_mul]
    norm_num
    dsimp [m]
    nlinarith [abs_nonneg t]
  have hlarge : 2*(1+3*(|2*t|+3)*(|2*t|+4)) ≤ (2*m)^2 := by
    nlinarith
  have hlog := Real.log_le_log (by positivity :
      (0:ℝ)<2*(1+3*(|2*t|+3)*(|2*t|+4))) hlarge
  rw [Real.log_pow] at hlog
  have h := mul_le_mul_of_nonneg_left hlog zetaLocalRemainderCoefficient_pos.le
  unfold zetaLocalErrorBudget
  dsimp [m] at h
  nlinarith

/-- A convenient enlargement of the already proved local real-part bound. -/
theorem zetaNegativeLogDerivative_re_budget {σ : ℝ}
    (hσ : 1 < σ) (hσ2 : σ ≤ 2) (t : ℝ) :
    (zetaNegativeLogDerivative ((σ:ℂ)+Complex.I*t)).re ≤
      (1/(((σ:ℂ)+Complex.I*t)-1)).re + zetaLocalErrorBudget t := by
  have h := zetaNegativeLogDerivative_local_re_upper hσ hσ2 t
  unfold zetaLocalErrorBudget
  linarith

/-- The error budget also applies when a specific nearby zero is retained. -/
theorem zetaNegativeLogDerivative_re_budget_of_zero {σ β t : ℝ}
    (hσ : 1 < σ) (hσ2 : σ ≤ 2) (hβ : 3/4 ≤ β)
    (ha : (β:ℂ)+Complex.I*t ≠ 1) (hz : riemannZeta ((β:ℂ)+Complex.I*t) = 0) :
    (zetaNegativeLogDerivative ((σ:ℂ)+Complex.I*t)).re ≤
      (1/(((σ:ℂ)+Complex.I*t)-1)).re - 1/(σ-β) + zetaLocalErrorBudget t := by
  have h := zetaNegativeLogDerivative_local_re_upper_of_zero hσ hσ2 hβ ha hz
  unfold zetaLocalErrorBudget
  linarith

end
end JacobsthalFormal
