import Mathlib.NumberTheory.Divisors
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat

namespace SharpBounds

/-- Abundant Integer Count A(20) ≥ C (Exact 3) (Abundant density checkpoint A(20)/20 ≈ 0.1500). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((Finset.filter (fun m => 2 * m < ∑ d ∈ Nat.divisors m, d) (Finset.Icc 1 20)).card : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (3) := by
  unfold target_pred
  exact_mod_cast (by decide +kernel : 3 ≤ ((Finset.Icc 1 20).filter (fun m => 2*m < ∑ d ∈ m.divisors, d)).card)
end SharpBounds

#print axioms SharpBounds.target_bound
