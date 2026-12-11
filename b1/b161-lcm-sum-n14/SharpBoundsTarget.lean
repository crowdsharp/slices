import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.BigOperators.Intervals

namespace SharpBounds

/-- LCM-Sum Function ∑_{k≤14} lcm(k, 14) (n = 14). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ k ∈ Finset.Icc 1 14, Nat.lcm k 14 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (910) := by
  unfold target_pred
  exact_mod_cast (by decide : 910 ≤ ∑ k ∈ Finset.Icc 1 14, Nat.lcm k 14)
end SharpBounds

#print axioms SharpBounds.target_bound
