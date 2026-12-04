import Pass72Manuscript
import TwinBrunSieve.LaurentPrimeCoefficients

namespace TwinBrunSieve.Certificate72
noncomputable abbrev etaRatio := (2*Real.eulerMascheroniConstant*kernelMoment 0-kernelMoment 1)/(kernelMoment 0/2)
theorem eta_ratio_enclosure : (818141755/10^8:ℝ) ≤ etaRatio ∧ etaRatio ≤ 818145023/10^8 := by
  rw [etaRatio,laurent_linear_coefficient_ratio]
  constructor <;> linarith only [prime_moment_enclosures.1,prime_moment_enclosures.2.1,
    euler_gamma_enclosure.1,euler_gamma_enclosure.2]

end TwinBrunSieve.Certificate72


