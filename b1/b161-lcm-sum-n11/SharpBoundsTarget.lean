import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.BigOperators.Intervals

namespace SharpBounds

/-- LCM-Sum Function ∑_{k≤11} lcm(k, 11) (n = 11). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ k ∈ Finset.Icc 1 11, Nat.lcm k 11 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (616) := by
  unfold target_pred
  exact_mod_cast (by decide : 616 ≤ ∑ k ∈ Finset.Icc 1 11, Nat.lcm k 11)
end SharpBounds

#print axioms SharpBounds.target_bound
