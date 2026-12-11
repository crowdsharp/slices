import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: 2-Level Canonical Free Energy Sandwich Frontier: Lower c₁ vs. Entropy Cap c₂ -/
noncomputable def pareto_pred (c1 c2 : ℝ) : Prop :=
  0 < c2 ∧ ∀ a b : ℝ,
    c1 ≤ Real.log (Real.exp (-a) + Real.exp (-b)) + min a b ∧
    Real.log (Real.exp (-a) + Real.exp (-b)) + min a b ≤ c2 * Real.log 2

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto

private theorem orderedGibbs (a b : ℝ) (h : a ≤ b) :
    0 ≤ Real.log (Real.exp (-a) + Real.exp (-b)) + a ∧
      Real.log (Real.exp (-a) + Real.exp (-b)) + a ≤ Real.log 2 := by
  have hlog : Real.log (Real.exp (-a) + Real.exp (-b)) + a =
      Real.log ((Real.exp (-a) + Real.exp (-b)) * Real.exp a) := by
    rw [Real.log_mul (by positivity) (Real.exp_pos a).ne', Real.log_exp]
  rw [hlog, add_mul, ← Real.exp_add, ← Real.exp_add]
  have ha : -a + a = 0 := by ring
  rw [ha, Real.exp_zero]
  have hlow : 1 ≤ 1 + Real.exp (-b+a) := by linarith [Real.exp_pos (-b+a)]
  have hhigh : 1+Real.exp (-b+a) ≤ 2 := by
    have he := Real.exp_le_one_iff.mpr (show -b+a ≤ 0 by linarith)
    linarith
  exact ⟨Real.log_nonneg hlow, Real.log_le_log (by positivity) hhigh⟩

theorem target_point : pareto_pred (0) (1) := by
  refine ⟨zero_lt_one, fun a b => ?_⟩
  simp only [one_mul]
  rcases le_total a b with hab | hba
  · simpa only [min_eq_left hab] using orderedGibbs a b hab
  · simpa only [min_eq_right hba, add_comm (Real.exp (-a))] using orderedGibbs b a hba

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
