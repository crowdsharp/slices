import TwinBrunSieve.GlobalPrimeLog
import TwinBrunSieve.ConvolutionRemainder

namespace TwinBrunSieve

/-- Exact A1/A2 formula with the manuscript's explicit prime sum. -/
theorem laurent_linear_coefficient_ratio (γ₀ : ℝ) :
    (2*γ₀*kernelMoment 0-kernelMoment 1)/(kernelMoment 0/2) =
      2*(manuscriptS1+2*γ₀) := by
  rw [kernelMoment_one_prime_sum]
  field_simp [ne_of_gt kernelMoment_zero_pos]
  <;> ring

/-- Exact A0/A2 formula with both explicit prime sums. -/
theorem laurent_constant_coefficient_ratio (γ₀ γ₁ : ℝ) :
    (kernelMoment 2/2-2*γ₀*kernelMoment 1+(γ₀^2-2*γ₁)*kernelMoment 0)/
      (kernelMoment 0/2) =
      (manuscriptS1+2*γ₀)^2+manuscriptS2-2*γ₀^2-4*γ₁ := by
  rw [kernelMoment_one_prime_sum,kernelMoment_two_prime_sums]
  field_simp [ne_of_gt kernelMoment_zero_pos]
  <;> ring

/-- Exact five-rough decomposition with the explicit prime-sum polynomial.
Quantitative control of the actual divisor error remains a separate task. -/
theorem fiveRoughJ_prime_polynomial_decomposition {u : ℝ} (hu : 0 < u) (γ₀ γ₁ : ℝ) :
    (fiveRoughJ u : ℝ) = (1/(12*twinConstant))*
      ((Real.log u)^2+2*(manuscriptS1+2*γ₀)*Real.log u+(manuscriptS1+2*γ₀)^2+
        manuscriptS2-2*γ₀^2-4*γ₁)+kernelConvolutionError (2*γ₀) (γ₀^2-2*γ₁) u := by
  rw [fiveRoughJ_laurent_decomposition hu (2*γ₀) (γ₀^2-2*γ₁),kernelLaurentPolynomial_prime_sums]

end TwinBrunSieve
