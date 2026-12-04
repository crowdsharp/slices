import TwinBrunSieve.H6TerminalTails
import TwinBrunSieve.PrimeProductTails
import TwinBrunSieve.ConvolutionRemainder

namespace TwinBrunSieve
open scoped BigOperators

noncomputable def h6PartialProduct (N : ℕ) : ℝ :=
  ∏ p ∈ primeCutoff N, (1+h6LocalExcess p)

theorem h6PartialProduct_nonneg (N : ℕ) : 0 ≤ h6PartialProduct N :=
  Finset.prod_nonneg (fun p hp => by linarith [h6LocalExcess_nonneg p])

theorem h6LocalFactor_hasProd :
    HasProd (fun p : Nat.Primes => 1+h6LocalExcess p) (kernelAbsoluteMass (2/5)) := by
  simpa only [h6LocalExcess,kernelAbsoluteMass,add_assoc] using
    kernelAbsWeight_eulerProduct (a:=2/5) (by norm_num)

end TwinBrunSieve
