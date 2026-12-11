import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.BigOperators.Intervals

namespace SharpBounds

/-- LCM-Sum Function ∑_{k≤5} lcm(k, 5) (n = 5). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ k ∈ Finset.Icc 1 5, Nat.lcm k 5 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (55) := by
  unfold target_pred
  exact_mod_cast (by decide : 55 ≤ ∑ k ∈ Finset.Icc 1 5, Nat.lcm k 5)
end SharpBounds

#print axioms SharpBounds.target_bound
