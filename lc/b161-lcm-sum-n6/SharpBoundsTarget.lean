import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.BigOperators.Intervals

namespace SharpBounds

/-- LCM-Sum Function ∑_{k≤6} lcm(k, 6) (n = 6). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ k ∈ Finset.Icc 1 6, Nat.lcm k 6 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (66) := by
  unfold target_pred
  exact_mod_cast (by decide : 66 ≤ ∑ k ∈ Finset.Icc 1 6, Nat.lcm k 6)
end SharpBounds

#print axioms SharpBounds.target_bound
