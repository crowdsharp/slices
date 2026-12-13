import Mathlib.Algebra.Field.GeomSum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Finite prefix-free partial sum of Chaitin's Ω bounded by `1`: any geometric prefix sum `∑_{k=1}^N 2^{-k} ≤ C` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ N : ℕ, ∑ k ∈ Finset.Icc 1 N, ((2 : ℝ) ^ (-(k : ℤ))) ≤ C

end SharpBounds

namespace SharpBounds

private theorem prefix_sum (N : ℕ) :
    (∑ k ∈ Finset.Icc 1 N, (2:ℝ)^(-(k:ℤ))) = 1-(2:ℝ)^(-(N:ℤ)) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (show 1 ≤ N+1 by omega),ih]
    have h : (2 : ℝ)^(-((N+1:ℕ):ℤ)) = (2 : ℝ)^(-(N:ℤ))/2 := by
      rw [show -((N+1:ℕ):ℤ) = -(N:ℤ)+(-1) by push_cast; ring,
        zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
      norm_num [div_eq_mul_inv]
    rw [h]
    ring

theorem target_bound : target_pred (1 : ℝ) := by
  intro N
  rw [prefix_sum]
  exact sub_le_self _ (zpow_nonneg (by norm_num) _)

end SharpBounds

#print axioms SharpBounds.target_bound
