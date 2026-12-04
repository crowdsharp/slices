import Pass90PeakBins
import Pass90PeakIntegral
import Pass74Eta
import TwinBrunSieve.RationalLogCertificates

namespace TwinBrunSieve.Certificate90Fourier
open scoped BigOperators

noncomputable abbrev regularTheta : ℝ := 40000/110103

theorem primitiveRat_exact (a : ℚ) : (primitiveRat a:ℝ)=peakPrimitive a := by
  unfold primitiveRat peakPrimitive
  push_cast
  rfl

theorem baselineRat_exact (v : ℚ) : (baselineRat v:ℝ) = linearWeight regularTheta v := by
  unfold baselineRat linearWeight regularTheta kernelDenom
  push_cast
  rfl

end TwinBrunSieve.Certificate90Fourier
