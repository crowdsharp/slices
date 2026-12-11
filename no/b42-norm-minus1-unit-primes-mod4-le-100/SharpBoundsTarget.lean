import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Squarefree

namespace SharpBounds

/-- Count of Odd Primes p ≤ 100 with Fundamental Unit Norm N(ε_p) = −1 in ℚ(√p) (p ≡ 1 mod 4, ≥ C) (`|{3 <= p <= 100 prime : p == 1 (mod 4)}| >= C  (9 -> sharp 11)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 3 100).filter (fun p => Nat.Prime p ∧ p % 4 = 1)).card : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (11 : ℝ) := by
  have h : ((Finset.Icc 3 100).filter (fun p => Nat.Prime p ∧ p % 4 = 1)).card = 11 :=
    by decide +kernel
  norm_num [target_pred, h]
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
