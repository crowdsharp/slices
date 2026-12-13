import WilsonPrimesDag.Specs
import Mathlib.Tactic.NormNum.Prime

open scoped Classical

namespace WilsonPrimesDag.ThirdWilsonPrime563GoldbergShard

private def factorialResidue (m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | n + 1 => ((n + 1) * factorialResidue m n) % m

private theorem factorialResidue_correct (m n : ℕ) :
    factorialResidue m n = Nat.factorial n % m := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [factorialResidue, Nat.factorial_succ, ih, Nat.mul_mod_mod]

set_option maxRecDepth 8000 in
private theorem remainder563 : factorialResidue (563 ^ 2) (563 - 1) = 563 ^ 2 - 1 := rfl
theorem wilson_prime_563_goldberg_ok : WilsonPrimesDag.Specs.ThirdWilsonPrime563GoldbergShardSpec := by
  change Nat.Prime 563 ∧ (563 ^ 2 : ℕ) ∣ (Nat.factorial (563 - 1) + 1)
  refine ⟨by norm_num, Nat.dvd_of_mod_eq_zero ?_⟩
  rw [Nat.add_mod, ← factorialResidue_correct (563 ^ 2) (563 - 1), remainder563]
  rfl

end WilsonPrimesDag.ThirdWilsonPrime563GoldbergShard
