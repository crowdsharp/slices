import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Birthday No-Collision Probability (k = 31, M = 365) (k = 31 people). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∏ i ∈ Finset.range 31, (1 - (i : ℝ) / 365) ≤ C

end SharpBounds

namespace SharpBounds

/-- Exact product for the first 31 independent draws from 365 equally likely days. -/
theorem birthdayExact :
    (∏ i ∈ Finset.range 31, (1 - (i : ℝ) / 365)) = (255051436353005279431635713710678713449538389962931196435401480393981952 / 946228235644163949713211772022211316252061451981213455784320831298828125 : ℝ) := by
  rw [Finset.prod_range_succ]
  repeat rw [Finset.prod_range_succ]
  norm_num

theorem target_bound : target_pred (255051436353005279431635713710678713449538389962931196435401480393981952 / 946228235644163949713211772022211316252061451981213455784320831298828125 : ℝ) := by
  exact birthdayExact.le

end SharpBounds

#print axioms SharpBounds.target_bound
