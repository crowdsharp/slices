import LiouvilleDivisorDag.Specs
namespace LiouvilleDivisorDag.PrimePowerDivisorSumAdapter
open LiouvilleDivisorDag.Specs
theorem prime_power_divisor_sum_ok : PrimePowerDivisorSumAdapterSpec := by
  intro p e hp
  have htau (k : ℕ) : tauNat (p ^ k) = k + 1 := by
    simp [tauNat, Nat.divisors_prime_pow hp]
  constructor <;> rw [Nat.sum_divisors_prime_pow hp] <;> simp only [htau]
#print axioms prime_power_divisor_sum_ok
end LiouvilleDivisorDag.PrimePowerDivisorSumAdapter
