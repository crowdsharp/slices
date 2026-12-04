import Pass107.Density
import Pass107.ClosedWindows
import Pass107.LateWindows

namespace Subcubic.Pass107
open Pass97 Pass95 Pass96 Oppermann

/-- Assemble the eight lower-sieve rows from the three early-window estimates
and the published analytic inputs used for W4 through W8. -/
theorem lower_sieve_of_early_rows_at_epsilon {F f C₂ : ℝ → ℝ}
    (hlower : PublishedPrimeSetLowerInput f C₂)
    (he : PublishedExtendedSieveForms Real.eulerMascheroniConstant F f)
    (hM : TailDensity Real.eulerMascheroniConstant)
    (hp : PartialMertensInput 100000 (7/25000)) (hC : C₂ (7/25000) ≤ 110)
    (h1 : AdjustedRow 0) (h2 : AdjustedRow 1) (h3 : AdjustedRow 2) : (∀ i, AdjustedRow i) := by
  intro i
  change AdjustedRow i
  fin_cases i
  · exact h1
  · exact h2
  · exact h3
  · exact W4_lower_at_epsilon hlower he.lower_initial hM hp hC
  · exact W5_lower_at_epsilon hlower he.lower_initial hM hp hC
  · exact W6_lower_at_epsilon hlower he hM hp hC
  · exact W7_lower_at_epsilon hlower he hM hp hC
  · exact W8_lower_at_epsilon hlower he hM hp hC

end Subcubic.Pass107
