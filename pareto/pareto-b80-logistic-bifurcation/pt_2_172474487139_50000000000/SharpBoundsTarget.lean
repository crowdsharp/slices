import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Analysis.Real.Sqrt

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (x y : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-b80-logistic-bifurcation`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Period-Doubling Cascade k vs. Bifurcation Parameter r_k -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  1 ≤ x ∧ 3 ≤ y ∧ ∃ r ∈ Set.Icc y 4, ((x ≤ 1 ∧ r = 3) ∨ (x ≤ 2 ∧ (r - 1) ^ 2 = 6))

theorem target_point : pareto_pred (2) (3.44948974278) := by
  refine ⟨by norm_num,by norm_num,1+Real.sqrt 6,⟨?_,?_⟩,Or.inr ⟨le_rfl,?_⟩⟩
  · have h : (2.44948974278:ℝ) ≤ Real.sqrt 6 :=
      (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
    linarith only [h]
  · have h : Real.sqrt 6 ≤ 3 := (Real.sqrt_le_iff).2 (by norm_num)
    linarith only [h]
  · rw [add_sub_cancel_left,Real.sq_sqrt (by norm_num)]

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
