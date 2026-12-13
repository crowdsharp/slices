import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Birthday No-Collision Probability (k = 34, M = 365) (k = 34 people). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∏ i ∈ Finset.range 34, (1 - (i : ℝ) / 365) ≤ C

end SharpBounds

namespace SharpBounds

/-- Exact product for the first 34 independent draws from 365 equally likely days. -/
theorem birthdayExact :
    (∏ i ∈ Finset.range 34, (1 - (i : ℝ) / 365)) = (9417953843545912458729868600309263811938473524407768331939490186189980940894208 / 46012358693198215903198062989595572451803523733171964366106142103672027587890625 : ℝ) := by
  rw [Finset.prod_range_succ]
  repeat rw [Finset.prod_range_succ]
  norm_num

theorem target_bound : target_pred (9417953843545912458729868600309263811938473524407768331939490186189980940894208 / 46012358693198215903198062989595572451803523733171964366106142103672027587890625 : ℝ) := by
  exact birthdayExact.le

end SharpBounds

#print axioms SharpBounds.target_bound
