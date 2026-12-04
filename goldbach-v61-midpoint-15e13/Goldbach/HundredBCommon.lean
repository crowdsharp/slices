import Goldbach.HundredBCosts

set_option Elab.async false
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace LogGridDP
namespace Rung0
namespace EightHundredMillion
namespace FortyBillion
namespace HundredBillion
open ArithmeticSupports SelbergCounting

theorem common_card_le_six {N : ℕ} (hN : 0 < N) (hmax : N ≤ 100000000000) (c : ℕ) :
    (commonPrimeWindow N c primes.toFinset).card ≤ 6 := by
  apply prime_divisor_card_le_six _ hN (by omega)
  · intro q hq
    exact ⟨(mem_deletionPrimeWindow.mp (commonPrimeWindow_subset N c primes.toFinset hq)).2.1,
      deletion_prime_ge_twentynine (commonPrimeWindow_subset N c primes.toFinset hq)⟩
  · intro q hq
    exact (mem_commonPrimeWindow.mp hq).2.1

theorem common_reciprocal_bound {N : ℕ} (hN : 0 < N) (hmax : N ≤ 100000000000) (c : ℕ) :
    (∑ q ∈ commonPrimeWindow N c primes.toFinset, 1/(q : ℝ)) ≤ (163/1000 : ℝ) :=
  six_prime_reciprocal_bound _
    (fun _q hq => ⟨(mem_deletionPrimeWindow.mp (commonPrimeWindow_subset N c primes.toFinset hq)).2.1,
      deletion_prime_ge_twentynine (commonPrimeWindow_subset N c primes.toFinset hq)⟩)
    (common_card_le_six hN hmax c)

end HundredBillion
end FortyBillion
end EightHundredMillion
end Rung0
end LogGridDP
end Goldbach
