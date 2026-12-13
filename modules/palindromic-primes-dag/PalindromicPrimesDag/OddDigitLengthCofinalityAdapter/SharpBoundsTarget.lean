import PalindromicPrimesDag.Specs

open scoped Classical

namespace PalindromicPrimesDag.OddDigitLengthCofinalityAdapter


theorem odd_digit_cofinal_pal_ok : PalindromicPrimesDag.Specs.OddDigitLengthCofinalityAdapterSpec := by
  intro h N
  obtain ⟨p, hp, hprime, hpal⟩ := h N
  have hN : N < 10 ^ N := Nat.lt_pow_self (by decide)
  have hpow : 10 ^ N ≤ 10 ^ (2 * N) := Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨p, hN.le.trans (hpow.trans hp), hprime, hpal⟩

end PalindromicPrimesDag.OddDigitLengthCofinalityAdapter
