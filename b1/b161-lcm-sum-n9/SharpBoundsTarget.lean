import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.BigOperators.Intervals

namespace SharpBounds

/-- LCM-Sum Function ∑_{k≤9} lcm(k, 9) (n = 9). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ k ∈ Finset.Icc 1 9, Nat.lcm k 9 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (279) := by
  unfold target_pred
  exact_mod_cast (by decide : 279 ≤ ∑ k ∈ Finset.Icc 1 9, Nat.lcm k 9)
end SharpBounds

#print axioms SharpBounds.target_bound
