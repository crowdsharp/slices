import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (c1 c2 : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `par-b63-christofides-vs-graham`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Approximation Ratio Frontier: Christofides TSP c₁ vs. Graham 2-Machine c₂ -/
noncomputable def pareto_pred (c1 c2 : ℝ) : Prop :=
  0 < c1 ∧ 0 < c2 ∧
  (∀ mst mm opt : ℝ, 0 ≤ opt → mst ≤ opt → mm ≤ opt / 2 → mst + mm ≤ c1 * opt) ∧
  (∀ opt last : ℝ, 0 < opt → 0 ≤ last → last ≤ opt → (2 * opt - last) / 2 + last ≤ c2 * opt)

theorem target_point : pareto_pred (3/2) (3/2) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · intro mst mm opt _ hm ht
    linarith
  · intro opt last _ _ hl
    linarith

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
