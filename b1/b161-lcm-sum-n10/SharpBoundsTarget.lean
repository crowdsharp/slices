import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.BigOperators.Intervals

namespace SharpBounds

/-- LCM-Sum Function ∑_{k≤10} lcm(k, 10) (n = 10). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ k ∈ Finset.Icc 1 10, Nat.lcm k 10 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (320) := by
  unfold target_pred
  exact_mod_cast (by decide : 320 ≤ ∑ k ∈ Finset.Icc 1 10, Nat.lcm k 10)
end SharpBounds

#print axioms SharpBounds.target_bound
