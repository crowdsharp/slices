import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Five-Prime 3 ∤ N Abundancy Ceiling ∏_{p∈{5,7,11,13,17}} p/(p − 1) ≤ C (17017 / 9216 < 2, Forcing ω(N) ≥ 6) (`prod_{p in {5, 7, 11, 13, 17}} p / (p - 1) <= C  (2 -> sharp 17017/9216 ≈ 1.846463)`). -/
def target_pred (C : ℝ) : Prop :=
  ((({5, 7, 11, 13, 17} : Finset ℕ)).prod (fun p => (p : ℝ) / ((p - 1 : ℕ) : ℝ))) ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (17017/9216 : ℝ) := by
  norm_num [target_pred,Finset.prod_insert]
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
