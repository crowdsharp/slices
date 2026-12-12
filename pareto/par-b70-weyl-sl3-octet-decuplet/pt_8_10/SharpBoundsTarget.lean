import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (c1 c2 : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `par-b70-weyl-sl3-octet-decuplet`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Weyl sl₃ Dimension Frontier: Octet V(1,1) c₁ vs. Decuplet V(3,0) c₂ -/
noncomputable def pareto_pred (c1 c2 : ℝ) : Prop :=
  let weylSl3 (a b : ℝ) : ℝ := (a + 1) * (b + 1) * (a + b + 2) / 2; c1 ≤ weylSl3 1 1 ∧ c2 ≤ weylSl3 3 0 ∧ ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 1 ≤ weylSl3 a b

theorem target_point : pareto_pred (8) (10) := by
  change (8 : ℝ) ≤ (1+1)*(1+1)*(1+1+2)/2 ∧
    (10 : ℝ) ≤ (3+1)*(0+1)*(3+0+2)/2 ∧
    ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 1 ≤ (a+1)*(b+1)*(a+b+2)/2
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro a b ha hb
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2), one_mul]
  have h₁ : (1:ℝ) ≤ a+1 := by linarith
  have h₂ : (1:ℝ) ≤ b+1 := by linarith
  have h₃ : (2:ℝ) ≤ a+b+2 := by linarith
  have h₄ : (1:ℝ) * 1 * 2 ≤ (a+1)*(b+1)*(a+b+2) :=
    mul_le_mul (mul_le_mul h₁ h₂ (by norm_num) (by positivity)) h₃
      (by norm_num) (by positivity)
  simpa only [one_mul] using h₄

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
