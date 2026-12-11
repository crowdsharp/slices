import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace SharpBounds

/-- Truncated Landau–Ramanujan Squared Euler Product (1/2) ∏_{p ∈ {3, 7, 11}} (1 − p⁻²)⁻¹ ≥ C (`(1/2) * prod_{p in {3, 7, 11}} p^2 / (p^2 - 1) >= C  (11/20 = 0.55 -> sharp 5929/10240 = 0.57900390625)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ (1 / 2 : ℝ) * (((({3, 7, 11} : Finset ℕ)).prod (fun p => ((p ^ 2 : ℕ) : ℝ) / (((p ^ 2 - 1 : ℕ) : ℝ)))))

end SharpBounds

namespace SharpBounds

set_option maxHeartbeats 800000 in
theorem target_bound : target_pred (5929/10240 : ℝ) := by
  unfold target_pred
  rw [Finset.prod_insert, Finset.prod_insert, Finset.prod_singleton] <;> norm_num
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
