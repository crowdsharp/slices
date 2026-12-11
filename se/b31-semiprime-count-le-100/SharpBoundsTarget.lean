import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factors
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

namespace SharpBounds

/-- Certified count `≥ C` of semiprimes (`n.primeFactorsList.length = 2`) in `[1, 100]` (`C = 34` exact). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ (((Finset.Icc 1 100).filter (fun n => n.primeFactorsList.length = 2)).card : ℝ)

end SharpBounds

namespace SharpBounds
set_option maxHeartbeats 800000 in
theorem target_bound : target_pred (34 : ℝ) := by
  have h : ((Finset.Icc 1 100).filter (fun n => n.primeFactorsList.length = 2)).card = 34 := by decide +kernel
  norm_num [target_pred, h]
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
