import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factors
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

namespace SharpBounds

/-- Exact Count of Almost-Primes P₂ (Ω(n) ≤ 2) in [2, 100] (`#{2 <= n <= 100 : Omega(n) <= 2} = C = 59`). -/
def target_pred (C : ℝ) : Prop :=
  (((Finset.Icc 2 100).filter (fun n => (Nat.primeFactorsList n).length ≤ 2)).card : ℝ) = C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (59 : ℝ) := by
  have h : ((Finset.Icc 2 100).filter (fun n => n.primeFactorsList.length ≤ 2)).card = 59 := by decide +kernel
  norm_num [target_pred, h]
end SharpBounds

#print axioms SharpBounds.target_bound
