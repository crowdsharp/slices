import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum.Prime

namespace SharpBounds

/-- Chebyshev's mod-4 prime race lead at `N = 100`: `π(100; 4, 3) - π(100; 4, 1) ≥ C` (exact `2`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let N : ℕ := 100
  C ≤ (((Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ p % 4 = 3)).card : ℝ) - (((Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ p % 4 = 1)).card : ℝ)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (2) := by
  unfold target_pred
  dsimp only
  rw [show ((Finset.Icc 1 100).filter (fun p => Nat.Prime p ∧ p % 4 = 3)).card = 13 by decide,
    show ((Finset.Icc 1 100).filter (fun p => Nat.Prime p ∧ p % 4 = 1)).card = 11 by decide]
  norm_num

end SharpBounds

#print axioms SharpBounds.target_bound
