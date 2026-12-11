import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.BigOperators.Intervals

namespace SharpBounds

/-- LCM-Sum Function ∑_{k≤13} lcm(k, 13) (n = 13). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ k ∈ Finset.Icc 1 13, Nat.lcm k 13 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1027) := by
  unfold target_pred
  exact_mod_cast (by decide : 1027 ≤ ∑ k ∈ Finset.Icc 1 13, Nat.lcm k 13)
end SharpBounds

#print axioms SharpBounds.target_bound
