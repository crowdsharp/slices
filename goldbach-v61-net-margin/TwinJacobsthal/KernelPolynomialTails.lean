import TwinJacobsthal.KernelPolynomialMain

open scoped BigOperators
namespace TwinJacobsthal
noncomputable section

theorem kernelPolynomial_tail_pointwise (f : ℕ → ℝ) (h0 : f 0=0)
    (a b c : ℝ) {x : ℝ} (hx : 0<x) {n : ℕ} (hn : n∉contourBelow x) :
    |f n*contourLogPolynomial a b c (x/(n:ℝ))| ≤
      (contourLogPolynomialMajorant a b c*x^(-(1/4:ℝ)))*kernelAbsWeight f (1/4) n := by
  by_cases hn0 : n=0
  · simp [hn0, h0, kernelAbsWeight]
  · have hnpos : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero hn0
    have hnx : x≤(n:ℝ) := by
      by_contra h
      exact hn (mem_contourBelow.mpr ⟨Nat.pos_of_ne_zero hn0, lt_of_not_ge h⟩)
    have hu : 1≤(n:ℝ)/x := (one_le_div hx).mpr hnx
    rw [abs_mul, show x/(n:ℝ)=((n:ℝ)/x)⁻¹ by rw [inv_div]]
    calc
      _ ≤ |f n| *(contourLogPolynomialMajorant a b c*((n:ℝ)/x)^(1/4:ℝ)) :=
        mul_le_mul_of_nonneg_left (contourLogPolynomial_inverse_bound a b c hu) (abs_nonneg _)
      _ = _ := by
        rw [Real.div_rpow hnpos.le hx.le, Real.rpow_neg hx.le, kernelAbsWeight]
        ring

theorem kernelPolynomial_tail_bound (f : ℕ → ℝ) (h0 : f 0=0)
    (hf : Summable (kernelAbsWeight f (1/4))) (a b c : ℝ) {x : ℝ} (hx : 0<x) :
    |∑' n : {n : ℕ // n∉contourBelow x}, f n*contourLogPolynomial a b c (x/(n:ℝ))| ≤
      contourLogPolynomialMajorant a b c*x^(-(1/4:ℝ))*(∑' n : ℕ, kernelAbsWeight f (1/4) n) := by
  have hi := (kernelPolynomial_integrand_norm_summable f h0 hf a b c hx).subtype
    {n : ℕ | n∉contourBelow x}
  have hw := hf.subtype {n : ℕ | n∉contourBelow x}
  have hK : 0≤contourLogPolynomialMajorant a b c*x^(-(1/4:ℝ)) :=
    mul_nonneg (contourLogPolynomialMajorant_nonneg a b c) (Real.rpow_nonneg hx.le _)
  calc
    _ ≤ ∑' n : {n : ℕ // n∉contourBelow x}, ‖f n*contourLogPolynomial a b c (x/(n:ℝ))‖ := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hi
    _ ≤ ∑' n : {n : ℕ // n∉contourBelow x},
        (contourLogPolynomialMajorant a b c*x^(-(1/4:ℝ)))*kernelAbsWeight f (1/4) n := by
      apply hi.tsum_le_tsum _ (hw.mul_left _)
      intro n
      simpa only [Real.norm_eq_abs] using kernelPolynomial_tail_pointwise f h0 a b c hx n.property
    _ = (contourLogPolynomialMajorant a b c*x^(-(1/4:ℝ)))*
        (∑' n : {n : ℕ // n∉contourBelow x}, kernelAbsWeight f (1/4) n) := tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hf.tsum_subtype_le _ _ (kernelAbsWeight_nonneg f (1/4))) hK

theorem kernelPolynomial_strict_decomposition (f : ℕ → ℝ) (h0 : f 0=0)
    (hf : Summable (kernelAbsWeight f (1/4))) (a b c : ℝ) {x : ℝ} (hx : 0<x) :
    (∑ n ∈ contourBelow x, f n*contourLogPolynomial a b c (x/(n:ℝ)))+
      (∑' n : {n : ℕ // n∉contourBelow x}, f n*contourLogPolynomial a b c (x/(n:ℝ))) =
      kernelPolynomialMain f a b c x := by
  rw [kernelPolynomialMain_eq_tsum f h0 hf a b c hx]
  exact (kernelPolynomial_integrand_summable f h0 hf a b c hx).sum_add_tsum_subtype_compl _

/-- The finite main sum differs from a fixed logarithmic polynomial by a quarter-power tail. -/
theorem kernelPolynomial_strict_error (f : ℕ → ℝ) (h0 : f 0=0)
    (hf : Summable (kernelAbsWeight f (1/4))) (a b c : ℝ) {x : ℝ} (hx : 0<x) :
    |(∑ n ∈ contourBelow x, f n*contourLogPolynomial a b c (x/(n:ℝ)))-
        kernelPolynomialMain f a b c x| ≤
      contourLogPolynomialMajorant a b c*x^(-(1/4:ℝ))*(∑' n : ℕ, kernelAbsWeight f (1/4) n) := by
  have he := kernelPolynomial_strict_decomposition f h0 hf a b c hx
  have hb := kernelPolynomial_tail_bound f h0 hf a b c hx
  rw [← he, sub_add_cancel_left, abs_neg]
  exact hb

end
end TwinJacobsthal
