import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Ideal Gas Adiabatic Index Frontier: Monatomic γ₁ vs. Diatomic γ₂ -/
noncomputable def pareto_pred (c1 c2 : ℝ) : Prop :=
  let γ (f : ℝ) : ℝ := (f + 2) / f; (∀ f : ℝ, 3 ≤ f → f ≤ 5 → γ 5 ≤ γ f ∧ γ f ≤ γ 3) ∧ c1 ≤ γ 3 ∧ c2 ≤ γ 5

theorem target_point : pareto_pred (5 / 3) (7 / 5) := by
  unfold pareto_pred
  dsimp only
  refine ⟨?_, by norm_num, by norm_num⟩
  intro f hf₃ hf₅
  have hf : 0 < f := by linarith
  constructor
  · norm_num
    apply (le_div_iff₀ hf).2
    linarith
  · norm_num
    apply (div_le_iff₀ hf).2
    linarith

#print axioms target_point
end CrowdSharp.Pareto
