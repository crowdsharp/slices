import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.BigOperators.Intervals

namespace SharpBounds

/-- LCM-Sum Function ∑_{k≤2} lcm(k, 2) (n = 2). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ k ∈ Finset.Icc 1 2, Nat.lcm k 2 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (4) := by
  unfold target_pred
  exact_mod_cast (by decide : 4 ≤ ∑ k ∈ Finset.Icc 1 2, Nat.lcm k 2)
end SharpBounds

#print axioms SharpBounds.target_bound
