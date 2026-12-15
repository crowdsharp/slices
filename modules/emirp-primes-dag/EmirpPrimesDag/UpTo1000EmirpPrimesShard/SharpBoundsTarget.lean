import EmirpPrimesDag.Specs
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

open scoped Classical

namespace EmirpPrimesDag.UpTo1000EmirpPrimesShard

open EmirpPrimesDag.Specs

theorem le1000_emirp_primes_ok : EmirpPrimesDag.Specs.UpTo1000EmirpPrimesShardSpec := by
  constructor
  · intro p hp
    interval_cases p <;> decide +kernel
  · intro N hN
    have he : rev10 1009 = 9001 := rfl
    refine ⟨1009, by omega, le_rfl, by norm_num, ?_, ?_⟩
    · rw [he]; decide
    · rw [he]; norm_num

end EmirpPrimesDag.UpTo1000EmirpPrimesShard
