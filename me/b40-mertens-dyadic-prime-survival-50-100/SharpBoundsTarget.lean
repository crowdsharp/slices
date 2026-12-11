import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace SharpBounds

/-- Dyadic Mertens Prime-Sieve Survival Product ∏_{50 < p ≤ 100, p Prime} (1 − 1/p) ≤ C (`prod_{50 < p <= 100, Prime(p)} (1 - 1/p) <= C  (9/10 = 0.90 -> sharp 0.86743865...)`). -/
def target_pred (C : ℝ) : Prop :=
  (((Finset.Icc 51 100).filter Nat.Prime).prod (fun p => (1 : ℝ) - (1 : ℝ) / (p : ℝ))) ≤ C

end SharpBounds

namespace SharpBounds
private theorem primesInRange :
    ((Finset.Icc 51 100).filter Nat.Prime) = ({53, 59, 61, 67, 71, 73, 79, 83, 89, 97} : Finset ℕ) := by
  decide +kernel

theorem target_bound : target_pred (3252515836605235200 / 3749562977351496827 : ℝ) := by
  unfold target_pred
  rw [primesInRange]
  norm_num [Finset.sum_insert, Finset.prod_insert]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
