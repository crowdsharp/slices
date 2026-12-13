import KummerVandiverDag.Specs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

open scoped Classical

namespace KummerVandiverDag.Primes11PlusKummerVandiverGate


private theorem smallPrime (p : ℕ) (hp : Nat.Prime p) (h₃ : 3 ≤ p) (h₁₀ : p ≤ 10) :
    p = 3 ∨ p = 5 ∨ p = 7 := by
  interval_cases p <;> norm_num at *

theorem p11_plus_kummer_vandiver_gate_ok : KummerVandiverDag.Specs.Primes11PlusKummerVandiverGateSpec := by
  intro h3 h5 h7 hlarge p hp hp3 I hI hpow
  by_cases h11 : 11 ≤ p
  · exact hlarge p hp h11 I hI hpow
  · have h10 : p ≤ 10 := by omega
    rcases smallPrime p hp hp3 h10 with h | h | h
    · subst p
      exact h3 I
    · subst p
      exact h5 I
    · subst p
      exact h7 I

end KummerVandiverDag.Primes11PlusKummerVandiverGate
