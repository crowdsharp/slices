import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Chebyshev Least Common Multiple lcm(1..10) = e^{ψ(10)} ≥ C (Exact 2520) (Exact integer Chebyshev exponential ψ(10) = log L_10). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Finset.Icc 1 10).lcm id : ℕ) : ℝ)

theorem target_bound : target_pred (2520) := by
  have h : (Finset.Icc (1 : ℕ) 10).lcm id = 2520 := rfl
  norm_num [target_pred, h]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
