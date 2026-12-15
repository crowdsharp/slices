import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (c1 c2 : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `par-b65-miller-rabin-vs-solovay`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Randomized Primality Error Frontier: Miller–Rabin c₁ vs. Solovay–Strassen c₂ -/
noncomputable def pareto_pred (c1 c2 : ℝ) : Prop :=
  0 < c1 ∧ 0 < c2 ∧ ∀ k : ℕ, 1 ≤ k →
    ((1 : ℝ) / 4) ^ k ≤ c1 ^ k ∧ ((1 : ℝ) / 2) ^ k ≤ c2 ^ k

theorem target_point : pareto_pred (1/4) (1/2) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro k _
  exact ⟨le_rfl, le_rfl⟩

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
