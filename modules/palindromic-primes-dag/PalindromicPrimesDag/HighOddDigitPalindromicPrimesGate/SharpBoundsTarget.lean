import PalindromicPrimesDag.Specs

open scoped Classical

namespace PalindromicPrimesDag.HighOddDigitPalindromicPrimesGate


theorem high_odd_pal_primes_gate_ok : PalindromicPrimesDag.Specs.HighOddDigitPalindromicPrimesGateSpec := by
  intro _ _ hcofinal htail
  apply hcofinal
  intro K
  let L := max 2 K
  obtain ⟨p, hbound, hprime, hpal⟩ := htail L (le_max_left 2 K)
  have hpow : 10 ^ (2 * K) ≤ 10 ^ (2 * L) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 2 (le_max_right 2 K))
  exact ⟨p, hpow.trans hbound, hprime, hpal⟩

end PalindromicPrimesDag.HighOddDigitPalindromicPrimesGate
