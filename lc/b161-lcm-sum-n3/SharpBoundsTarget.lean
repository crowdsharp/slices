import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.BigOperators.Intervals

namespace SharpBounds

/-- LCM-Sum Function ∑_{k≤3} lcm(k, 3) (n = 3). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ k ∈ Finset.Icc 1 3, Nat.lcm k 3 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (12) := by
  unfold target_pred
  exact_mod_cast (by decide : 12 ≤ ∑ k ∈ Finset.Icc 1 3, Nat.lcm k 3)
end SharpBounds

#print axioms SharpBounds.target_bound
