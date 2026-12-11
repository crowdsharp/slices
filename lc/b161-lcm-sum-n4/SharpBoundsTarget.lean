import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.BigOperators.Intervals

namespace SharpBounds

/-- LCM-Sum Function ∑_{k≤4} lcm(k, 4) (n = 4). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ k ∈ Finset.Icc 1 4, Nat.lcm k 4 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (24) := by
  unfold target_pred
  exact_mod_cast (by decide : 24 ≤ ∑ k ∈ Finset.Icc 1 4, Nat.lcm k 4)
end SharpBounds

#print axioms SharpBounds.target_bound
