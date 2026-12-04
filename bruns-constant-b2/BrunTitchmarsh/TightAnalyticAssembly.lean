import BrunTitchmarsh.CertifiedAnalyticWindows
import BrunTitchmarsh.OriginTransfer
import BrunTitchmarsh.ImprovedEta210
import BrunTitchmarsh.LargeRangeApplications
import BrunTitchmarsh.SmallPrimeEnvelope
import BrunTitchmarsh.SmallLengthCertificates
import BrunTitchmarsh.SharpGlobalBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import BrunTitchmarsh.LogUpperCertificate

/-! Explicit strong tail and the reduced +2.42 gap, with all prior results retained. -/
namespace BrunTitchmarsh

/-- The stronger +2.4225 floor has a fully explicit all-origin analytic tail. -/
theorem primeCounting_24225_explicit_analytic_all_origins {x y : ℝ}
    (hy : 58309200000000 ≤ y) :
    intervalPrimeCount x y < 2*y/(Real.log y+969/400) := by
  by_cases h0 : y ≤ 647880000000000
  · exact strong3000_all_origins hy h0
  by_cases h1 : y ≤ 6461800000000000000
  · exact strong10000_all_origins (by linarith) h1
  · exact strong_infinite_all_origins (by linarith)

end BrunTitchmarsh
