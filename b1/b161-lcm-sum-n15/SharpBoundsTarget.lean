import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.BigOperators.Intervals

namespace SharpBounds

/-- LCM-Sum Function ∑_{k≤15} lcm(k, 15) (n = 15). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ k ∈ Finset.Icc 1 15, Nat.lcm k 15 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1110) := by
  unfold target_pred
  exact_mod_cast (by decide : 1110 ≤ ∑ k ∈ Finset.Icc 1 15, Nat.lcm k 15)
end SharpBounds

#print axioms SharpBounds.target_bound
