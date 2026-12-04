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

end TwinBrunSieve
