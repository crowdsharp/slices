import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (c1 c2 : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `par-b63-lse-sandwich-frontier`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Log-Sum-Exp Smooth Maximum Lower vs. Upper Gap Frontier (c₁, c₂) -/
noncomputable def pareto_pred (c1 c2 : ℝ) : Prop :=
  0 < c2 ∧ ∀ x y : ℝ,
    c1 ≤ Real.log (Real.exp x + Real.exp y) - max x y ∧
    Real.log (Real.exp x + Real.exp y) - max x y ≤ c2 * Real.log 2

theorem target_point : pareto_pred (0) (1) := by
  refine ⟨zero_lt_one,?_⟩
  intro x y
  have hpos : 0 < Real.exp x + Real.exp y := add_pos (Real.exp_pos _) (Real.exp_pos _)
  have hl : Real.exp (max x y) ≤ Real.exp x + Real.exp y := by
    rcases le_total x y with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (Real.exp_nonneg _)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (Real.exp_nonneg _)
  have hu : Real.exp x + Real.exp y ≤ 2 * Real.exp (max x y) := by
    simpa only [two_mul] using add_le_add
      (Real.exp_le_exp.mpr (le_max_left x y)) (Real.exp_le_exp.mpr (le_max_right x y))
  have hlogl : max x y ≤ Real.log (Real.exp x+Real.exp y) :=
    (Real.le_log_iff_exp_le hpos).2 hl
  have hlogu : Real.log (Real.exp x+Real.exp y) ≤ max x y+Real.log 2 := by
    apply (Real.log_le_iff_le_exp hpos).2
    rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2),mul_comm]
    exact hu
  exact ⟨by linarith only [hlogl],by linarith only [hlogu]⟩

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
