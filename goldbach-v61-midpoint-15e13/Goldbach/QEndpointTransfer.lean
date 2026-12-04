import Goldbach.QArithmeticBridge
import Mathlib.Topology.Order.OrderClosed

/-! Passing a continuous upper bound through the strict/inclusive endpoint.
No continuity of Q6 itself is asserted: that arithmetic sum has jumps. -/
open scoped Topology
open Filter Set
noncomputable section
namespace Goldbach
namespace ArithmeticSupports

theorem Q6Inclusive_bound_of_strict {W : ℝ} (hW : 0 ≤ W) {F : ℝ → ℝ}
    (hF : ContinuousWithinAt F (Ioi W) W)
    (hbound : ∀ x, W < x → TwinJacobsthal.Q6 x ≤ F x) : Q6Inclusive W ≤ F W := by
  apply ge_of_tendsto hF
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (Q6Inclusive_le_strict hW hx).trans (hbound x hx)

theorem Q_bound_of_strict {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p)
    {W : ℝ} (hW : 0 ≤ W) {F : ℝ → ℝ} (hF : ContinuousWithinAt F (Ioi W) W)
    (hbound : ∀ x, W < x → TwinJacobsthal.Q6 x ≤ F x) : Q P W ≤ F W :=
  (Q_le_Q6Inclusive hP hW).trans (Q6Inclusive_bound_of_strict hW hF hbound)

end ArithmeticSupports
end Goldbach
