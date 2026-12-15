import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Birthday No-Collision Probability (k = 24, M = 365) (k = 24 people). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∏ i ∈ Finset.range 24, (1 - (i : ℝ) / 365) ≤ C

end SharpBounds

namespace SharpBounds

/-- Exact product for the first 24 independent draws from 365 equally likely days. -/
theorem birthdayExact :
    (∏ i ∈ Finset.range 24, (1 - (i : ℝ) / 365)) = (12653308669646542094342414703885030909179106331761573888 / 27408537393008102795780565710206448860593479156494140625 : ℝ) := by
  rw [Finset.prod_range_succ]
  repeat rw [Finset.prod_range_succ]
  norm_num

theorem target_bound : target_pred (12653308669646542094342414703885030909179106331761573888 / 27408537393008102795780565710206448860593479156494140625 : ℝ) := by
  exact birthdayExact.le

end SharpBounds

#print axioms SharpBounds.target_bound
