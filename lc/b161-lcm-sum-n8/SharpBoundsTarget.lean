import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.BigOperators.Intervals

namespace SharpBounds

/-- LCM-Sum Function ∑_{k≤8} lcm(k, 8) (n = 8). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ k ∈ Finset.Icc 1 8, Nat.lcm k 8 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (176) := by
  unfold target_pred
  exact_mod_cast (by decide : 176 ≤ ∑ k ∈ Finset.Icc 1 8, Nat.lcm k 8)
end SharpBounds

#print axioms SharpBounds.target_bound
