import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.BigOperators.Intervals

namespace SharpBounds

/-- LCM-Sum Function ∑_{k≤16} lcm(k, 16) (n = 16). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ k ∈ Finset.Icc 1 16, Nat.lcm k 16 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1376) := by
  unfold target_pred
  exact_mod_cast (by decide : 1376 ≤ ∑ k ∈ Finset.Icc 1 16, Nat.lcm k 16)
end SharpBounds

#print axioms SharpBounds.target_bound
