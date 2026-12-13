import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Planck Blackbody Sandwich Frontier: Wien Lower c₁ vs. Rayleigh–Jeans Upper c₂ -/
noncomputable def pareto_pred (c1 c2 : ℝ) : Prop :=
  0 < c2 ∧ ∀ x : ℝ, 0 < x →
    c1 * Real.exp (-x) ≤ 1 / (Real.exp x - 1) ∧ 1 / (Real.exp x - 1) ≤ c2 / x

theorem target_point : pareto_pred 1 1 := by
  refine ⟨by positivity, ?_⟩
  intro x hx
  have hden : x ≤ Real.exp x - 1 := by linarith [Real.add_one_le_exp x]
  have hpos : 0 < Real.exp x - 1 := hx.trans_le hden
  constructor
  · rw [one_mul, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hpos (sub_le_self _ zero_le_one)
  · exact one_div_le_one_div_of_le hx hden

#print axioms target_point
end CrowdSharp.Pareto
