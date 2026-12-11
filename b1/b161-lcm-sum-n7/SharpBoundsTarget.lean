import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.BigOperators.Intervals

namespace SharpBounds

/-- LCM-Sum Function ∑_{k≤7} lcm(k, 7) (n = 7). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ k ∈ Finset.Icc 1 7, Nat.lcm k 7 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (154) := by
  unfold target_pred
  exact_mod_cast (by decide : 154 ≤ ∑ k ∈ Finset.Icc 1 7, Nat.lcm k 7)
end SharpBounds

#print axioms SharpBounds.target_bound
