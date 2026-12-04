import Goldbach.Targets
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.IntervalCases

namespace Goldbach

/-- A prime plus 1 supplies the paper's allowed exceptional small representations. -/
theorem one_prime_good {p : ℕ} (hp : p.Prime) :
    GoodPair (1+p) 1 p ∧ bigOmega (1*p) = 1 := by
  constructor
  · exact ⟨by omega, hp.pos, rfl, by simpa using hp.squarefree⟩
  · simp [bigOmega, Nat.primeFactorsList_prime hp]

theorem two_distinct_primes_good {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hc : p.Coprime q) : GoodPair (p+q) p q ∧ bigOmega (p*q) = 2 := by
  constructor
  · exact ⟨hp.pos, hq.pos, rfl, (Nat.squarefree_mul hc).mpr ⟨hp.squarefree,hq.squarefree⟩⟩
  · rw [bigOmega_mul hp.ne_zero hq.ne_zero]
    simp [bigOmega, Nat.primeFactorsList_prime hp, Nat.primeFactorsList_prime hq]

/-- Exceptional cases 2,...,6, first supplied in Pass01. -/
theorem base_two_through_six {N : ℕ} (hlo : 2 ≤ N) (hhi : N ≤ 6) :
    Targets.AllIntegerAt N := by
  interval_cases N
  · refine ⟨1,1,?_,?_,?_⟩
    · norm_num [GoodPair]
    · norm_num [bigOmega]
    · omega
  · have h := one_prime_good (p := 2) (by norm_num)
    exact ⟨1,2,h.1,by omega,by omega⟩
  · have h := one_prime_good (p := 3) (by norm_num)
    exact ⟨1,3,h.1,by omega,by omega⟩
  · have h := two_distinct_primes_good (p := 2) (q := 3)
      (by norm_num) (by norm_num) (by norm_num [Nat.Coprime])
    exact ⟨2,3,h.1,by omega,by omega⟩
  · have h := one_prime_good (p := 5) (by norm_num)
    exact ⟨1,5,h.1,by omega,by omega⟩

end Goldbach
