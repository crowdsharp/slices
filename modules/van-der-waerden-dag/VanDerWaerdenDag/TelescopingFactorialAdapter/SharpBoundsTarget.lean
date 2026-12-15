import VanDerWaerdenDag.Specs
import Mathlib.Tactic.FieldSimp
namespace VanDerWaerdenDag.TelescopingFactorialAdapter
open VanDerWaerdenDag.Specs
theorem telescoping_factorial_ok : TelescopingFactorialAdapterSpec := by
  have h (m : ℕ) :
      (∏ k ∈ Finset.range m, ((((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) ^ (k + 1))) =
        (Nat.factorial (m + 1) : ℝ) / (((m + 1 : ℕ) : ℝ) ^ (m + 1)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      change (∏ k ∈ Finset.range (m + 1), _) =
        (Nat.factorial (m + 2) : ℝ) / (((m + 2 : ℕ) : ℝ) ^ (m + 2))
      rw [Finset.prod_range_succ, ih, div_pow, Nat.factorial_succ (m + 1), Nat.cast_mul,
        pow_succ (((m + 2 : ℕ) : ℝ)) (m + 1)]
      have ha : (((m + 1 : ℕ) : ℝ)) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero m)
      have hb : (((m + 1 + 1 : ℕ) : ℝ)) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (m + 1))
      field_simp
  intro n hn
  cases n with
  | zero => omega
  | succ m => exact h m
#print axioms telescoping_factorial_ok
end VanDerWaerdenDag.TelescopingFactorialAdapter
