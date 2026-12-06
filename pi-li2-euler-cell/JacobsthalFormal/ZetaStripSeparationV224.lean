import JacobsthalFormal.ZetaExtendedDerivativeV224
set_option autoImplicit false
namespace JacobsthalFormal
open Set Metric
noncomputable section

/-- Nearby heights have comparable explicit error budgets. -/
theorem zetaLocalErrorBudget_nearby {u t : ℝ} (hut : |u-t| ≤ 2) :
    zetaLocalErrorBudget u ≤ 2*zetaLocalErrorBudget t := by
  have hu : |u| ≤ |t|+2 := by
    have h := abs_add_le (u-t) t
    rw [sub_add_cancel] at h
    linarith
  let m : ℝ := 1+3*(|t|+3)*(|t|+4)
  have hm : 2 ≤ m := by dsimp [m]; nlinarith [abs_nonneg t, sq_nonneg |t|]
  have hu2 : |u|^2 ≤ (|t|+2)^2 := pow_le_pow_left₀ (abs_nonneg _) hu 2
  have hp : 1+3*(|u|+3)*(|u|+4) ≤ 4*m := by
    dsimp [m]
    nlinarith [abs_nonneg t, sq_nonneg |t|]
  have hlarge : 2*(1+3*(|u|+3)*(|u|+4)) ≤ (2*m)^2 := by nlinarith
  have hl := Real.log_le_log (by positivity : (0:ℝ)<2*(1+3*(|u|+3)*(|u|+4))) hlarge
  rw [Real.log_pow] at hl
  have h := mul_le_mul_of_nonneg_left hl zetaLocalRemainderCoefficient_pos.le
  unfold zetaLocalErrorBudget
  dsimp [m] at h
  nlinarith

/-- Width at a nearby height is at least half the width at the reference height. -/
theorem zetaZeroFreeWidth_nearby {u t : ℝ} (hut : |u-t| ≤ 2) :
    zetaZeroFreeWidth t/2 ≤ zetaZeroFreeWidth u := by
  have hu : 0 < zetaLocalErrorBudget u := lt_of_lt_of_le zero_lt_one (zetaLocalErrorBudget_ge_one u)
  have ht : 0 < zetaLocalErrorBudget t := lt_of_lt_of_le zero_lt_one (zetaLocalErrorBudget_ge_one t)
  have h := zetaLocalErrorBudget_nearby hut
  unfold zetaZeroFreeWidth
  have he : (1/(1000*zetaLocalErrorBudget t))/2 = 1/(2000*zetaLocalErrorBudget t) := by ring
  rw [he]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-- Every zero in the local expansion is separated from the inner quarter-strip. -/
theorem zetaLocalZero_separation {s a : ℂ}
    (hs : 1-zetaZeroFreeWidth s.im/4 ≤ s.re)
    (ha : a ∈ zetaDiskZeros ((2:ℂ)+Complex.I*s.im) (5/4)) :
    zetaZeroFreeWidth s.im/4 ≤ ‖s-a‖ := by
  have hmem := (mem_zetaDiskZeros _ a _).mp ha
  have him : |a.im-s.im| ≤ 2 := by
    have h := (Complex.abs_im_le_norm (a-((2:ℂ)+Complex.I*s.im))).trans
      (mem_closedBall_iff_norm.mp hmem.1)
    simp only [Complex.sub_im, Complex.add_im, Complex.im_ofNat, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, zero_add] at h
    linarith
  have hw := zetaZeroFreeWidth_nearby him
  have hz := zetaZero_re_lt_strip_boundary hmem.2.1 hmem.2.2
  have hr := Complex.re_le_norm (s-a)
  simp only [Complex.sub_re] at hr
  change s.re-a.re ≤ ‖s-a‖ at hr
  linarith

/-- Points in the quarter-strip up to real part 2 lie in the enlarged local disk. -/
theorem zetaQuarterStrip_mem_extended {s : ℂ}
    (hs : 1-zetaZeroFreeWidth s.im/4 ≤ s.re) (hs2 : s.re ≤ 2) :
    s ∈ closedBall ((2:ℂ)+Complex.I*s.im) (9/8) := by
  have hw := zetaZeroFreeWidth_le s.im
  have he : s-((2:ℂ)+Complex.I*s.im) = ((s.re-2:ℝ):ℂ) := by
    apply Complex.ext <;> simp
  rw [mem_closedBall_iff_norm, he, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonpos (by linarith)]
  linarith

end
end JacobsthalFormal
