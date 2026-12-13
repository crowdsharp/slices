import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (c1 c2 : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `par-b70-exceptional-e7-vs-e8`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Exceptional Lie Algebra Dimension Frontier: dim E₇ (c₁) vs. dim E₈ (c₂) -/
noncomputable def pareto_pred (c1 c2 : ℝ) : Prop :=
  let dimLie (r h : ℕ) : ℕ := r * (h + 1); c1 ≤ (dimLie 7 18 : ℝ) ∧ c2 ≤ (dimLie 8 30 : ℝ) ∧ ∀ r h : ℕ, r ≤ dimLie r h

theorem target_point : pareto_pred (133) (248) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro r h
  exact Nat.le_mul_of_pos_right r (Nat.succ_pos h)

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
