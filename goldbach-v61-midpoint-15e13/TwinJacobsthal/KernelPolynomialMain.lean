import TwinJacobsthal.ContourLogMoments

namespace TwinJacobsthal
noncomputable section

/-- The fixed polynomial obtained from three convergent logarithmic moments. -/
def kernelPolynomialMain (f : ℕ → ℝ) (a b c x : ℝ) : ℝ :=
  a*kernelLogMoment f 0*(Real.log x)^2+
    (b*kernelLogMoment f 0-2*a*kernelLogMoment f 1)*Real.log x+
    (c*kernelLogMoment f 0-b*kernelLogMoment f 1+a*kernelLogMoment f 2)

theorem kernelPolynomial_integrand_expand (f : ℕ → ℝ) (h0 : f 0=0)
    (a b c : ℝ) {x : ℝ} (hx : 0<x) (n : ℕ) :
    f n*contourLogPolynomial a b c (x/(n:ℝ)) =
      (a*(Real.log x)^2+b*Real.log x+c)*kernelLogTerm f 0 n+
      (-2*a*Real.log x-b)*kernelLogTerm f 1 n+a*kernelLogTerm f 2 n := by
  by_cases hn : n=0
  · simp [hn, h0, kernelLogTerm]
  · have hn0 : (n:ℝ)≠0 := by exact_mod_cast hn
    unfold contourLogPolynomial kernelLogTerm
    rw [Real.log_div hx.ne' hn0]
    ring

theorem kernelPolynomial_integrand_summable (f : ℕ → ℝ) (h0 : f 0=0)
    (hf : Summable (kernelAbsWeight f (1/4))) (a b c : ℝ) {x : ℝ} (hx : 0<x) :
    Summable (fun n : ℕ => f n*contourLogPolynomial a b c (x/(n:ℝ))) := by
  have h0s := kernelLogTerm_summable f h0 hf (k:=0) (by decide)
  have h1s := kernelLogTerm_summable f h0 hf (k:=1) (by decide)
  have h2s := kernelLogTerm_summable f h0 hf (k:=2) (by decide)
  simp_rw [kernelPolynomial_integrand_expand f h0 a b c hx]
  exact ((h0s.mul_left _).add (h1s.mul_left _)).add (h2s.mul_left _)

theorem kernelPolynomial_integrand_norm_summable (f : ℕ → ℝ) (h0 : f 0=0)
    (hf : Summable (kernelAbsWeight f (1/4))) (a b c : ℝ) {x : ℝ} (hx : 0<x) :
    Summable (fun n : ℕ => ‖f n*contourLogPolynomial a b c (x/(n:ℝ))‖) :=
  (kernelPolynomial_integrand_summable f h0 hf a b c hx).norm

theorem kernelPolynomialMain_eq_tsum (f : ℕ → ℝ) (h0 : f 0=0)
    (hf : Summable (kernelAbsWeight f (1/4))) (a b c : ℝ) {x : ℝ} (hx : 0<x) :
    kernelPolynomialMain f a b c x =
      ∑' n : ℕ, f n*contourLogPolynomial a b c (x/(n:ℝ)) := by
  have h0s := kernelLogTerm_summable f h0 hf (k:=0) (by decide)
  have h1s := kernelLogTerm_summable f h0 hf (k:=1) (by decide)
  have h2s := kernelLogTerm_summable f h0 hf (k:=2) (by decide)
  simp_rw [kernelPolynomial_integrand_expand f h0 a b c hx]
  rw [((h0s.mul_left _).add (h1s.mul_left _)).tsum_add (h2s.mul_left _),
    (h0s.mul_left _).tsum_add (h1s.mul_left _), tsum_mul_left, tsum_mul_left, tsum_mul_left]
  unfold kernelPolynomialMain kernelLogMoment
  ring

end
end TwinJacobsthal
