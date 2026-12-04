import Pass97.ClosedWindows
import Pass97.LateWindows

namespace Subcubic.Pass97
open Pass95 Pass96 Oppermann

/-- Assemble the eight lower-sieve rows from the three early-window estimates
and the published analytic inputs used for W4 through W8. -/
theorem lower_sieve_of_early_rows {F f C₂ : ℝ → ℝ}
    (hlower : PublishedPrimeSetLowerInput f C₂)
    (he : PublishedExtendedSieveForms Real.eulerMascheroniConstant F f)
    (hM : MertensLowerInput Real.eulerMascheroniConstant)
    (hp : PartialMertensInput 100000 (7/25000)) (hC : LowerCoefficientInput C₂)
    (h1 : LowerRow 0) (h2 : LowerRow 1) (h3 : LowerRow 2) : LowerSieveInput := by
  intro i
  change LowerRow i
  fin_cases i
  · exact h1
  · exact h2
  · exact h3
  · exact W4_lower hlower he.lower_initial hM hp hC
  · exact W5_lower hlower he.lower_initial hM hp hC
  · exact W6_lower hlower he hM hp hC
  · exact W7_lower hlower he hM hp hC
  · exact W8_lower hlower he hM hp hC

end Subcubic.Pass97
