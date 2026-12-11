import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Contractible `d`-simplex Euler characteristic `∑_{k=0}^d (-1)^k * choose (d+1) (k+1) ≥ C` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ d : ℕ, C ≤ ∑ k ∈ Finset.range (d + 1), ((-1 : ℝ) ^ k) * (Nat.choose (d + 1) (k + 1) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1) := by
  intro d
  have h := add_pow (-1:ℝ) 1 (d+1)
  rw [show (-1:ℝ)+1=0 by norm_num,zero_pow (by omega),Finset.sum_range_succ'] at h
  simp only [pow_zero,one_pow,mul_one,one_mul,Nat.choose_zero_right,Nat.cast_one,pow_succ, mul_neg_one,neg_mul,Finset.sum_neg_distrib] at h
  linarith
end SharpBounds

#print axioms SharpBounds.target_bound
