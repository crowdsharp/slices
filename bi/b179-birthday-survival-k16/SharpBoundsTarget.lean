import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Birthday No-Collision Probability (k = 16, M = 365) (k = 16 people). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∏ i ∈ Finset.range 16, (1 - (i : ℝ) / 365) ≤ C

end SharpBounds

namespace SharpBounds

/-- Exact product for the first 16 independent draws from 365 equally likely days. -/
theorem birthdayExact :
    (∏ i ∈ Finset.range 16, (1 - (i : ℝ) / 365)) = (311649258998837552646684412001452032 / 435023731684643602206043205908203125 : ℝ) := by
  rw [Finset.prod_range_succ]
  repeat rw [Finset.prod_range_succ]
  norm_num

theorem target_bound : target_pred (311649258998837552646684412001452032 / 435023731684643602206043205908203125 : ℝ) := by
  exact birthdayExact.le

end SharpBounds

#print axioms SharpBounds.target_bound
