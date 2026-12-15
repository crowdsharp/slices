import BunyakovskyPolynomialDag.Specs
import Mathlib.Tactic.Ring

open scoped Classical

namespace BunyakovskyPolynomialDag.FixedEvenDivisorCounterexampleWitness


theorem fixed_even_divisor_bunyakovsky_ok : BunyakovskyPolynomialDag.Specs.FixedEvenDivisorCounterexampleWitnessSpec := by
  intro n hn
  let s := n ^ 2 + n + 2
  have hs : (s : ℤ) = (n : ℤ) ^ 2 + (n : ℤ) + 2 := by simp [s]
  have hD : 2 ∣ s := by
    let a := n / 2
    have he : n = 2 * a ∨ n = 2 * a + 1 := by dsimp [a]; omega
    rcases he with he | he
    · refine ⟨2 * a ^ 2 + a + 1, ?_⟩
      change n ^ 2 + n + 2 = _
      rw [he]
      ring
    · refine ⟨2 * a ^ 2 + 3 * a + 2, ?_⟩
      change n ^ 2 + n + 2 = _
      rw [he]
      ring
  rw [← hs, Int.natAbs_natCast]
  refine ⟨by exact_mod_cast hD, ?_⟩
  intro hp
  have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hD
  dsimp [s] at he
  omega

end BunyakovskyPolynomialDag.FixedEvenDivisorCounterexampleWitness
