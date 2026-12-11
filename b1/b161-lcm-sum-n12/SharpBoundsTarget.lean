import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.BigOperators.Intervals

namespace SharpBounds

/-- LCM-Sum Function ∑_{k≤12} lcm(k, 12) (n = 12). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ k ∈ Finset.Icc 1 12, Nat.lcm k 12 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (468) := by
  unfold target_pred
  exact_mod_cast (by decide : 468 ≤ ∑ k ∈ Finset.Icc 1 12, Nat.lcm k 12)
end SharpBounds

#print axioms SharpBounds.target_bound
