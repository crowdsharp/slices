import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Birthday No-Collision Probability (k = 26, M = 365) (k = 26 people). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∏ i ∈ Finset.range 26, (1 - (i : ℝ) / 365) ≤ C

end SharpBounds

namespace SharpBounds

/-- Exact product for the first 26 independent draws from 365 equally likely days. -/
theorem birthdayExact :
    (∏ i ∈ Finset.range 26, (1 - (i : ℝ) / 365)) = (293404921431764018083611912153686096722045117620887375314944 / 730300478836700898993573173348450829890513252124786376953125 : ℝ) := by
  rw [Finset.prod_range_succ]
  repeat rw [Finset.prod_range_succ]
  norm_num

theorem target_bound : target_pred (293404921431764018083611912153686096722045117620887375314944 / 730300478836700898993573173348450829890513252124786376953125 : ℝ) := by
  exact birthdayExact.le

end SharpBounds

#print axioms SharpBounds.target_bound
