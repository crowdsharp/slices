import SloaneDigitPersistDag.Specs
import Mathlib.Algebra.BigOperators.Ring.List

open scoped Classical

namespace SloaneDigitPersistDag.ZeroDigitOneStepAndStrictDescentWitness

private theorem product_bound (n : ℕ) : 0 < n → (Nat.digits 10 n).prod ≤ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases h : n < 10
    · rw [Nat.digits_of_lt _ _ hn.ne' h]
      simp
    · have hdpos : 0 < n / 10 := by omega
      have hdlt : n / 10 < n := by omega
      have ihd := ih _ hdlt hdpos
      rw [Nat.digits_def' (by decide : 1 < 10) hn, List.prod_cons]
      have hb := Nat.mul_le_mul (show n % 10 ≤ 9 by omega) ihd
      omega

private theorem product_strict (n : ℕ) (hn : 10 ≤ n) : (Nat.digits 10 n).prod < n := by
  have hdpos : 0 < n / 10 := by omega
  have hb := Nat.mul_le_mul (show n % 10 ≤ 9 by omega) (product_bound _ hdpos)
  rw [Nat.digits_def' (by decide : 1 < 10) (by omega : 0 < n), List.prod_cons]
  omega
theorem zero_digit_descent_persist_ok : SloaneDigitPersistDag.Specs.ZeroDigitOneStepAndStrictDescentWitnessSpec := by
  constructor
  · intro n hn
    change (if n < 10 then n else (Nat.digits 10 n).prod) < n
    rw [ite_eq_right (by omega)]
    exact product_strict n hn
  · intro n hn hz
    change (if n < 10 then n else (Nat.digits 10 n).prod) = 0
    rw [ite_eq_right (by omega)]
    exact List.prod_eq_zero_iff.mpr hz

end SloaneDigitPersistDag.ZeroDigitOneStepAndStrictDescentWitness
