import JacobsthalFormal.ZetaContourGrowthV224

/-! A concrete exponential-square-root height choice and a fully explicit
decaying bound for the relative smoothed Mangoldt error. -/
set_option autoImplicit false
namespace JacobsthalFormal
noncomputable section

def smoothedMangoldtDecayCoefficient : ℝ :=
  2*(4000*zetaContourLinearConstant+zetaContourQuadraticConstant)+
    2*Real.exp 1*(1+zetaContourQuadraticConstant)/Real.pi+6*Real.exp 1/Real.pi

def smoothedMangoldtContourHeight (x : ℝ) : ℝ := Real.exp (Real.sqrt (Real.log x))

def smoothedMangoldtDecayBound (x : ℝ) : ℝ :=
  smoothedMangoldtDecayCoefficient*(Real.log x)^2*
    Real.exp (-Real.sqrt (Real.log x)/(4000*zetaContourLinearConstant))

theorem smoothedMangoldtDecayCoefficient_pos : 0 < smoothedMangoldtDecayCoefficient := by
  have := zetaContourLinearConstant_ge_one
  have := zetaContourQuadraticConstant_pos
  unfold smoothedMangoldtDecayCoefficient
  positivity

theorem smoothedMangoldtContourHeight_pos (x : ℝ) : 0 < smoothedMangoldtContourHeight x :=
  Real.exp_pos _

theorem smoothedMangoldtDecayBound_nonneg (x : ℝ) : 0 ≤ smoothedMangoldtDecayBound x := by
  have := smoothedMangoldtDecayCoefficient_pos
  unfold smoothedMangoldtDecayBound
  positivity

/-- Combining all three contour contributions at height exp u. -/
theorem smoothedMangoldtRelativeError_exp_height {x u : ℝ}
    (hu : 1 ≤ u) (hx : Real.log x = u^2) :
    smoothedMangoldtRelativeError x (Real.exp u) ≤
      smoothedMangoldtDecayCoefficient*u^4*Real.exp (-u/(4000*zetaContourLinearConstant)) := by
  have hC := zetaContourLinearConstant_ge_one
  have hD := zetaContourQuadraticConstant_pos
  have hA := zetaLocalErrorBudget_exp_bound hu
  have hQ := zetaContourBound_exp_bound hu
  have hAn := zetaLocalErrorBudget_ge_one (Real.exp u)
  have hu0 : 0 ≤ u := by linarith
  have hu2 : 1 ≤ u^2 := by nlinarith [sq_nonneg (u-1)]
  have huu2 : u ≤ u^2 := by nlinarith [sq_nonneg (u-1)]
  have hu24 : u^2 ≤ u^4 := by nlinarith [sq_nonneg (u^2-1)]
  have hT : 1 ≤ Real.exp u := Real.one_le_exp hu0
  have hT2 : Real.exp u ≤ (Real.exp u)^2 := by nlinarith [sq_nonneg (Real.exp u-1)]
  have hCn : 0 < 4000*zetaContourLinearConstant := by positivity
  have hAn' : 0 < 4000*zetaLocalErrorBudget (Real.exp u) := by positivity
  have hfrac : u/(4000*zetaContourLinearConstant) ≤
      u^2/(4000*zetaLocalErrorBudget (Real.exp u)) := by
    apply (div_le_div_iff₀ hCn hAn').mpr
    have := mul_le_mul_of_nonneg_left hA hu0
    nlinarith
  have hleftExp : Real.exp (-Real.log x/(4000*zetaLocalErrorBudget (Real.exp u))) ≤
      Real.exp (-u/(4000*zetaContourLinearConstant)) := by
    apply Real.exp_le_exp.mpr
    rw [hx, neg_div, neg_div]
    exact neg_le_neg hfrac
  have hbudget : 4000*zetaLocalErrorBudget (Real.exp u)+zetaContourBound (Real.exp u) ≤
      (4000*zetaContourLinearConstant+zetaContourQuadraticConstant)*u^2 := by
    have := mul_le_mul_of_nonneg_left huu2 (show 0 ≤ zetaContourLinearConstant by linarith)
    nlinarith
  have hleft : 2*Real.exp (-Real.log x/(4000*zetaLocalErrorBudget (Real.exp u)))*
      (4000*zetaLocalErrorBudget (Real.exp u)+zetaContourBound (Real.exp u)) ≤
      (2*(4000*zetaContourLinearConstant+zetaContourQuadraticConstant))*u^4*
        Real.exp (-u/(4000*zetaContourLinearConstant)) := by
    have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hleftExp (by norm_num)) hbudget
      (by have := zetaContourBound_nonneg (Real.exp u); positivity)
      (by positivity : 0 ≤ 2*Real.exp (-u/(4000*zetaContourLinearConstant)))
    have hp := mul_le_mul_of_nonneg_left hu24
      (show 0 ≤ 2*(4000*zetaContourLinearConstant+zetaContourQuadraticConstant)*
        Real.exp (-u/(4000*zetaContourLinearConstant)) by positivity)
    nlinarith only [hprod, hp]
  have hunit : u/(4000*zetaContourLinearConstant) ≤ u := by
    apply (div_le_iff₀ hCn).mpr
    nlinarith [mul_le_mul_of_nonneg_left hC hu0]
  have hinv : (Real.exp u)⁻¹ ≤ Real.exp (-u/(4000*zetaContourLinearConstant)) := by
    rw [← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    rw [neg_div]
    exact neg_le_neg hunit
  have hinv2 : ((Real.exp u)^2)⁻¹ ≤ Real.exp (-u/(4000*zetaContourLinearConstant)) :=
    ((inv_le_inv₀ (by positivity : 0 < (Real.exp u)^2) (Real.exp_pos u)).mpr hT2).trans hinv
  have hhorizontalNumerator : 1/Real.exp u+zetaContourBound (Real.exp u) ≤
      (1+zetaContourQuadraticConstant)*u^2 := by
    have hi : 1/Real.exp u ≤ 1 := (one_div_le_one_div_of_le (by norm_num) hT).trans_eq (by norm_num)
    nlinarith
  have hhorizontal : 2*Real.exp 1*(1/Real.exp u+zetaContourBound (Real.exp u))/
      (Real.pi*(Real.exp u)^2) ≤
      (2*Real.exp 1*(1+zetaContourQuadraticConstant)/Real.pi)*u^4*
        Real.exp (-u/(4000*zetaContourLinearConstant)) := by
    have hprod := mul_le_mul hhorizontalNumerator hinv2 (inv_nonneg.mpr (sq_nonneg _))
      (by positivity : 0 ≤ (1+zetaContourQuadraticConstant)*u^2)
    have hm := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 2*Real.exp 1/Real.pi by positivity)
    have hp := mul_le_mul_of_nonneg_left hu24
      (show 0 ≤ (2*Real.exp 1*(1+zetaContourQuadraticConstant)/Real.pi)*
        Real.exp (-u/(4000*zetaContourLinearConstant)) by positivity)
    simp only [div_eq_mul_inv, mul_inv_rev] at hm hp ⊢
    nlinarith only [hm, hp]
  have htrunc : 6*Real.exp 1*(Real.log x)^2/(Real.pi*Real.exp u) ≤
      (6*Real.exp 1/Real.pi)*u^4*Real.exp (-u/(4000*zetaContourLinearConstant)) := by
    have hm := mul_le_mul_of_nonneg_left hinv
      (show 0 ≤ (6*Real.exp 1/Real.pi)*u^4 by positivity)
    rw [hx]
    simp only [div_eq_mul_inv, mul_inv_rev] at hm ⊢
    nlinarith only [hm]
  unfold smoothedMangoldtRelativeError smoothedMangoldtDecayCoefficient
  simp only [div_eq_mul_inv, mul_inv_rev] at hleft hhorizontal htrunc ⊢
  nlinarith only [hleft, hhorizontal, htrunc]

/-- The chosen height yields a completely numerical decay bound for x>=e. -/
theorem smoothedMangoldtRelativeError_chosen_height {x : ℝ} (hx : Real.exp 1 ≤ x) :
    smoothedMangoldtRelativeError x (smoothedMangoldtContourHeight x) ≤
      smoothedMangoldtDecayBound x := by
  have hl : 1 ≤ Real.log x := by simpa using Real.log_le_log (Real.exp_pos 1) hx
  have hu : 1 ≤ Real.sqrt (Real.log x) := by
    have := Real.sqrt_le_sqrt hl
    simpa using this
  have hs : (Real.sqrt (Real.log x))^2 = Real.log x := Real.sq_sqrt (by linarith)
  have h := smoothedMangoldtRelativeError_exp_height hu hs.symm
  have h4 : (Real.sqrt (Real.log x))^4 = (Real.log x)^2 := by nlinarith [sq_nonneg (Real.log x)]
  simpa only [smoothedMangoldtContourHeight, smoothedMangoldtDecayBound, h4] using h

/-- An explicit unconditional exponentially decaying error for the arithmetic sum. -/
theorem smoothedMangoldtSum_decay_bound {x : ℝ} (hx : Real.exp 1 ≤ x) :
    |smoothedMangoldtSum x/x-1/2| ≤ smoothedMangoldtDecayBound x :=
  (smoothedMangoldtSum_relative_error hx (smoothedMangoldtContourHeight_pos x)).trans
    (smoothedMangoldtRelativeError_chosen_height hx)

end
end JacobsthalFormal
