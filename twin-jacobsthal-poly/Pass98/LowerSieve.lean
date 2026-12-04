import Pass97.RemainingWindows
import Pass98.Window1
import Pass98.Window2
import Pass98.Window3

namespace Subcubic.Pass98
open Pass95 Pass96 Pass97 Oppermann

/-- All eight corrected windows meet their lower-sieve allowance under the
published sieve and Mertens inputs. -/
theorem lower_sieve {F f C₂ : ℝ → ℝ}
    (hlower : PublishedPrimeSetLowerInput f C₂)
    (hext : PublishedExtendedSieveForms Real.eulerMascheroniConstant F f)
    (hM : MertensLowerInput Real.eulerMascheroniConstant)
    (hp : PartialMertensInput 100000 (7/25000)) (hC : LowerCoefficientInput C₂) : LowerSieveInput :=
  lower_sieve_of_early_rows hlower hext hM hp hC
    (W1_lower hlower hext.lower_initial hM hp hC)
    (W2_lower hlower hext.lower_initial hM hp hC)
    (W3_lower hlower hext.lower_initial hM hp hC)

/-- With the lower-sieve rows proved, the upper prime-deletion estimates are
the remaining window-specific hypothesis for the improved count. -/
theorem count_floor_of_upper_deletion {F f C₂ : ℝ → ℝ}
    (hlower : PublishedPrimeSetLowerInput f C₂)
    (hext : PublishedExtendedSieveForms Real.eulerMascheroniConstant F f)
    (hM : MertensLowerInput Real.eulerMascheroniConstant)
    (hp : PartialMertensInput 100000 (7/25000)) (hC : LowerCoefficientInput C₂)
    (hsq : PrimeSquareIntervalInput) (hpi : PrimeCountingInput)
    (hupper : UpperDeletionInput) {x : ℝ} (hx : 1≤x) (hstart : windowStart ≤ X x) :
    (4862440/100000000:ℝ)*countScale x < (witnessSet x).ncard :=
  improved_count_floor hsq hpi (lower_sieve hlower hext hM hp hC) hupper hx hstart

end Subcubic.Pass98
