import Pass107.Density
import Pass107.RemainingWindows
import Pass107.Window1
import Pass107.Window2
import Pass107.Window3

namespace Subcubic.Pass107
open Pass98 Pass97 Pass95 Pass96 Oppermann

/-- All eight corrected windows meet their lower-sieve allowance under the
published sieve and Mertens inputs. -/
theorem lower_sieve_at_epsilon {F f C₂ : ℝ → ℝ}
    (hlower : PublishedPrimeSetLowerInput f C₂)
    (hext : PublishedExtendedSieveForms Real.eulerMascheroniConstant F f)
    (hM : TailDensity Real.eulerMascheroniConstant)
    (hp : PartialMertensInput 100000 (7/25000)) (hC : C₂ (7/25000) ≤ 110) : (∀ i, AdjustedRow i) :=
  lower_sieve_of_early_rows_at_epsilon hlower hext hM hp hC
    (W1_lower_at_epsilon hlower hext.lower_initial hM hp hC)
    (W2_lower_at_epsilon hlower hext.lower_initial hM hp hC)
    (W3_lower_at_epsilon hlower hext.lower_initial hM hp hC)

end Subcubic.Pass107
