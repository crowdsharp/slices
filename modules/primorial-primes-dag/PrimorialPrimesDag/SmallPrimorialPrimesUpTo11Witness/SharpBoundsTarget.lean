import PrimorialPrimesDag.Specs
import Mathlib.Tactic.NormNum.Prime

open scoped Classical

namespace PrimorialPrimesDag.SmallPrimorialPrimesUpTo11Witness


theorem primorial_primes_le11_ok : PrimorialPrimesDag.Specs.SmallPrimorialPrimesUpTo11WitnessSpec := by
  have h2 : PrimorialPrimesDag.Specs.primorialUpTo 2 + 1 = 3 := by decide
  have h3 : PrimorialPrimesDag.Specs.primorialUpTo 3 + 1 = 7 := by decide
  have h5 : PrimorialPrimesDag.Specs.primorialUpTo 5 + 1 = 31 := by decide
  have h7 : PrimorialPrimesDag.Specs.primorialUpTo 7 + 1 = 211 := by decide
  have h11 : PrimorialPrimesDag.Specs.primorialUpTo 11 + 1 = 2311 := by decide
  unfold PrimorialPrimesDag.Specs.SmallPrimorialPrimesUpTo11WitnessSpec
  rw [h2, h3, h5, h7, h11]
  norm_num

end PrimorialPrimesDag.SmallPrimorialPrimesUpTo11Witness
