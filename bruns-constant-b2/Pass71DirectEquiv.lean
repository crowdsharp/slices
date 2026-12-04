import Pass71Direct
import Mathlib.Data.Nat.Prime.Defs

namespace TwinBrunSieve.Certificate71.Direct

theorem isPrime_iff_natPrime (p : Nat) : IsPrime p ↔ p.Prime := by
  rw [Nat.prime_def_lt']
  simp only [IsPrime,Nat.dvd_iff_mod_eq_zero]

end TwinBrunSieve.Certificate71.Direct
