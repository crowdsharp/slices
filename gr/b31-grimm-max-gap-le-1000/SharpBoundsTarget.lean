import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Nat

namespace SharpBounds

/-- Upper bound `C` on consecutive prime gaps below `1000`: every `n ∈ [2, 999]` has a prime in `(n, n + C]` (`C = 20` exact). -/
def target_pred (C : ℝ) : Prop :=
  2 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → n ≤ 999 → ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ (p : ℝ) ≤ (n : ℝ) + C

end SharpBounds
namespace SharpBounds
private def smallFactorial : ℕ := 263130836933693530167218012160000000
private theorem smallFactorial_value : (32 : ℕ).factorial = smallFactorial := by decide +kernel

-- The finite certificate uses fast coprimality tests for 32 < n < 33².
private def primeTest (n : ℕ) : Bool :=
  if 32 < n ∧ n < 1089 then decide (n.Coprime smallFactorial)
  else decide (2 ≤ n ∧ n.minFac = n)

private theorem prime_correct (n : ℕ) : primeTest n = true ↔ Nat.Prime n := by
  by_cases hb : 32 < n ∧ n < 1089
  · rw [primeTest, ite_eq_left hb, decide_eq_true_eq, ← smallFactorial_value,
      Nat.coprime_factorial_iff (by omega : n ≠ 1)]
    constructor
    · intro h
      by_contra hnp
      have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
      nlinarith only [hs, hb.2, Nat.mul_self_le_mul_self (show 33 ≤ n.minFac by omega)]
    · intro hp
      simpa only [hp.minFac_eq] using hb.1
  · simp only [primeTest, ite_eq_right hb, decide_eq_true_eq, Nat.prime_def_minFac]

private def gapCheck (n : ℕ) : Bool := (List.range' (n + 1) 20).any primeTest

set_option maxRecDepth 8192 in
private theorem gapsCertified : (List.range' 2 998).all gapCheck = true := by decide +kernel

theorem target_bound : target_pred 20 := by
  refine ⟨by norm_num, ?_⟩
  intro n hlo hhi
  have hn : n ∈ List.range' 2 998 := List.mem_range'.mpr ⟨n - 2, by omega, by omega⟩
  obtain ⟨p, hp, hprime⟩ := List.any_eq_true.mp (List.all_eq_true.mp gapsCertified n hn)
  obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hp
  exact ⟨n + 1 + 1 * i, (prime_correct _).mp hprime, by omega,
    by exact_mod_cast (show n + 1 + 1 * i ≤ n + 20 by omega)⟩
end SharpBounds
#print axioms SharpBounds.target_bound
