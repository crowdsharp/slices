import TwinBrunSieve.KernelLogMoments

namespace TwinBrunSieve
open scoped BigOperators

/-- Actual logarithmic moments of the five-rough kernel. -/
noncomputable def kernelMoment (k : ℕ) : ℝ :=
  ∑' n : ℕ, (fiveRoughKernel n : ℝ) * (Real.log (n : ℝ))^k

noncomputable def divisorLogPolynomial (b c t : ℝ) : ℝ := t^2/2+b*t+c

/-- The polynomial obtained by summing the shifted divisor polynomial. -/
noncomputable def kernelLaurentPolynomial (b c t : ℝ) : ℝ :=
  kernelMoment 0/2*t^2 + (b*kernelMoment 0-kernelMoment 1)*t +
    (kernelMoment 2/2-b*kernelMoment 1+c*kernelMoment 0)

theorem kernelMoment_hasSum (k : ℕ) :
    HasSum (fun n : ℕ => (fiveRoughKernel n : ℝ)*(Real.log (n : ℝ))^k)
      (kernelMoment k) := (kernel_log_moments k).hasSum

theorem kernelMoment_zero : kernelMoment 0 = ∑' n : ℕ, (fiveRoughKernel n : ℝ) := by
  simp [kernelMoment]

theorem kernel_polynomial_term_expansion (b c t : ℝ) (n : ℕ) :
    (fiveRoughKernel n : ℝ)*divisorLogPolynomial b c (t-Real.log (n : ℝ)) =
      (t^2/2+b*t+c)*((fiveRoughKernel n : ℝ)*(Real.log (n : ℝ))^0) -
      (t+b)*((fiveRoughKernel n : ℝ)*(Real.log (n : ℝ))^1) +
      (1/2)*((fiveRoughKernel n : ℝ)*(Real.log (n : ℝ))^2) := by
  unfold divisorLogPolynomial
  ring

/-- Infinite polynomial expansion justified by the proved moments. -/
theorem kernel_polynomial_hasSum (b c t : ℝ) :
    HasSum (fun n : ℕ => (fiveRoughKernel n : ℝ)*
      divisorLogPolynomial b c (t-Real.log (n : ℝ)))
      (kernelLaurentPolynomial b c t) := by
  have h := (((kernelMoment_hasSum 0).mul_left (t^2/2+b*t+c)).sub
    ((kernelMoment_hasSum 1).mul_left (t+b))).add
    ((kernelMoment_hasSum 2).mul_left (1/2))
  have he : (fun n : ℕ => (fiveRoughKernel n : ℝ)*
      divisorLogPolynomial b c (t-Real.log (n : ℝ))) =
      (fun n : ℕ => (t^2/2+b*t+c)*((fiveRoughKernel n : ℝ)*(Real.log (n : ℝ))^0) -
      (t+b)*((fiveRoughKernel n : ℝ)*(Real.log (n : ℝ))^1) +
      (1/2)*((fiveRoughKernel n : ℝ)*(Real.log (n : ℝ))^2)) := by
    funext n; exact kernel_polynomial_term_expansion b c t n
  rw [he]
  convert h using 1
  unfold kernelLaurentPolynomial
  ring

theorem kernel_polynomial_abs_summable (b c t : ℝ) :
    Summable (fun n : ℕ => |(fiveRoughKernel n : ℝ)*
      divisorLogPolynomial b c (t-Real.log (n : ℝ))|) :=
  (kernel_polynomial_hasSum b c t).summable.abs

theorem kernel_log_div_term {u : ℝ} (hu : 0 < u) (b c : ℝ) (n : ℕ) :
    (fiveRoughKernel n : ℝ)*divisorLogPolynomial b c (Real.log (u/(n : ℝ))) =
    (fiveRoughKernel n : ℝ)*divisorLogPolynomial b c (Real.log u-Real.log (n : ℝ)) := by
  by_cases hn : n=0
  · subst n; simp
  · rw [Real.log_div (ne_of_gt hu) (by exact_mod_cast hn)]

theorem kernel_log_div_polynomial_hasSum {u : ℝ} (hu : 0 < u) (b c : ℝ) :
    HasSum (fun n : ℕ => (fiveRoughKernel n : ℝ)*
      divisorLogPolynomial b c (Real.log (u/(n : ℝ))))
      (kernelLaurentPolynomial b c (Real.log u)) := by
  have he := funext (kernel_log_div_term hu b c)
  rw [he]
  exact kernel_polynomial_hasSum b c (Real.log u)

/-- Moment substitution needed for the paper's coefficient ratios.
The derivative/product identities producing these hypotheses are separate. -/
theorem kernelLaurentPolynomial_of_moment_identities
    (b c M S₁ S₂ t : ℝ)
    (h0 : kernelMoment 0 = M)
    (h1 : kernelMoment 1 = -S₁*M)
    (h2 : kernelMoment 2 = (S₁^2+S₂)*M) :
    kernelLaurentPolynomial b c t =
      M/2*(t^2+2*(S₁+b)*t+(S₁+b)^2+S₂-b^2+2*c) := by
  unfold kernelLaurentPolynomial
  rw [h0,h1,h2]
  ring

end TwinBrunSieve
