import TwinJacobsthal.Pass98Core
import TwinJacobsthal.Pass98Signed

open scoped BigOperators
open Goldbach Goldbach.ArithmeticSupports Goldbach.LogDP
namespace TwinJacobsthal.Pass98

theorem signed_lower_from_19 {q : ℕ} {X : ℝ} (hq : 19 ≤ q)
    (hlo : 1 ≤ X) (hhi : X ≤ 5) :
    let W := (q:ℝ)^X
    let B := roughPrimes (⌊W⌋₊+1) \ roughPrimes q
    1-2/X ≤ LogDP.sieveDensity (roughPrimes q) *
      ∑ D ∈ B.powerset.filter (fun D => D.card < 5),
        (-1 : ℝ)^D.card*(∏ p ∈ D, jWeight p)*J0Inclusive (W/(primeProduct D : ℝ)) := by
  by_cases hlarge : 32 ≤ q
  · exact Pass98Core.signed_lower hlarge hlo hhi
  · exact signed_lower_19_31 hq (by omega) hlo hhi

end TwinJacobsthal.Pass98
