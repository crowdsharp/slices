import Mathlib.Data.Nat.Factors
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace SharpBounds

/-- Liouville Summatory |L(140)| Upper Bound (N = 140). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (|(∑ n ∈ Finset.Icc 1 140, ((-1 : ℤ) ^ (Nat.primeFactorsList n).length))| : ℝ) ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (8) := by
  unfold target_pred
  simp_rw [← Int.cast_pow]
  rw [← Int.cast_sum, ← Int.cast_abs]
  exact_mod_cast (by decide +kernel : |∑ n ∈ Finset.Icc 1 140, (-1 : ℤ) ^ (Nat.primeFactorsList n).length| ≤ 8)
end SharpBounds

#print axioms SharpBounds.target_bound
