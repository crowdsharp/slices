import GaussRealClassOneDag.Specs
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.Data.Rat.Lemmas

open scoped Classical

namespace GaussRealClassOneDag.PrimeNotRationalSquareFieldWitness


theorem prime_not_rat_sq_ok : GaussRealClassOneDag.Specs.PrimeNotRationalSquareFieldWitnessSpec := by
  intro p hp r h
  apply (Nat.prime_iff.mp hp).not_isSquare
  apply Rat.isSquare_natCast_iff.mp
  exact ⟨r, by simpa only [zero_mul, add_zero, pow_two] using h.symm⟩

end GaussRealClassOneDag.PrimeNotRationalSquareFieldWitness
