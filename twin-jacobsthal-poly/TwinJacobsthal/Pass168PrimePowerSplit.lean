import TwinJacobsthal.Pass168Factorial

namespace TwinJacobsthal.Pass168
open scoped BigOperators
noncomputable section

/-- Isolate the Chebyshev mass and the two error sums in the weighted
factorial identity. The first discrepancy uses primes and the second
uses exponents at least two. -/
theorem weighted_log_factorial_split (N : ℕ) :
    weightedLogFactorial N = Pass100.primeLogBefore (N+1) +
      (∑ p ∈ (N+1).primesBelow, ((mobiusStep (N/p):ℝ)-1)*Real.log p) +
      ∑ p ∈ (N+1).primesBelow, ∑ e ∈ Finset.Ico 2 (N+2),
        (mobiusStep (N/p^e):ℝ)*Real.log p := by
  have hE : Finset.Ico 1 (N+2) = insert 1 (Finset.Ico 2 (N+2)) := by
    ext e
    simp only [Finset.mem_Ico,Finset.mem_insert]
    omega
  have h1 : 1 ∉ Finset.Ico 2 (N+2) := by simp
  rw [weighted_log_factorial_eq_prime_power_sum]
  simp only [hE,Finset.sum_insert h1,pow_one,Finset.sum_add_distrib]
  unfold Pass100.primeLogBefore
  simp only [sub_mul,one_mul,Finset.sum_sub_distrib]
  ring

end
end TwinJacobsthal.Pass168
