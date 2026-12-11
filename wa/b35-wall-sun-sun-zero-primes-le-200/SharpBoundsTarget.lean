import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Data.Nat.Fib.Basic

namespace SharpBounds

/-- Certified Absence of Fibonacci Wall–Sun–Sun Primes p ∈ [7, 200] (Count = C = 0) (`#{7 <= p <= 200 prime : p^2 | Fib(p - (p|5))} = C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  (((Finset.Icc 7 200).filter (fun p => p.Prime ∧ (p ^ 2) ∣ Nat.fib (if p % 5 = 1 ∨ p % 5 = 4 then p - 1 else p + 1))).card : ℝ) ≤ C ∧ 0 ≤ C

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (0 : ℝ) := by
  unfold target_pred
  rw [Nat.fib_eq_fastFib]
  have h : ((Finset.Icc 7 200).filter (fun p => p.Prime ∧
     (p^2) ∣ Nat.fastFib (if p % 5 = 1 ∨ p % 5 = 4 then p - 1 else p + 1))).card = 0 :=
    by decide +kernel
  norm_num [h]
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
