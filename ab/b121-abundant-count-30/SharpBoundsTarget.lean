import Mathlib.NumberTheory.Divisors
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat

namespace SharpBounds

/-- Abundant Integer Count A(30) ≥ C (Exact 5) (Abundant density checkpoint A(30)/30 ≈ 0.1667). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((Finset.filter (fun m => 2 * m < ∑ d ∈ Nat.divisors m, d) (Finset.Icc 1 30)).card : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (5) := by
  unfold target_pred
  exact_mod_cast (by decide +kernel : 5 ≤ ((Finset.Icc 1 30).filter (fun m => 2*m < ∑ d ∈ m.divisors, d)).card)
end SharpBounds

#print axioms SharpBounds.target_bound
