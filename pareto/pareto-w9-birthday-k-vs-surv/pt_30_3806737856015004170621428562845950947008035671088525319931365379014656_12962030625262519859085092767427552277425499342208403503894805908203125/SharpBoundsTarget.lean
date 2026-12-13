import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Samples k vs. Birthday Survival Prob (M=365) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  15 ≤ x ∧ 0 < y ∧ ∃ k ∈ ({15, 23, 30} : Finset ℕ), x ≤ (k : ℝ) ∧ ∏ i ∈ Finset.range k, (1 - (i : ℝ) / 365) ≤ y

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto

/-- Exact product for the first 30 independent draws from 365 equally likely days. -/
theorem birthdayExact :
    (∏ i ∈ Finset.range 30, (1 - (i : ℝ) / 365)) = (3806737856015004170621428562845950947008035671088525319931365379014656 / 12962030625262519859085092767427552277425499342208403503894805908203125 : ℝ) := by
  rw [Finset.prod_range_succ]
  repeat rw [Finset.prod_range_succ]
  norm_num

theorem target_point : pareto_pred (30 : ℝ) (3806737856015004170621428562845950947008035671088525319931365379014656 / 12962030625262519859085092767427552277425499342208403503894805908203125 : ℝ) := by
  exact ⟨by norm_num, by norm_num, 30, by simp, le_rfl, birthdayExact.le⟩

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
