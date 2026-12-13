import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (c1 c2 : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `par-b69-golomb-g4-vs-g5`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Optimal Golomb Ruler Frontier: G(4) c₁ vs. G(5) c₂ -/
noncomputable def pareto_pred (c1 c2 : ℝ) : Prop :=
  (∃ (L : ℕ) (A : Finset ℕ), A.card = 4 ∧ (∀ a ∈ A, a ≤ L) ∧
    (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a < b → c < d → b - a = d - c → a = c ∧ b = d) ∧ (L : ℝ) ≤ c1) ∧
  (∃ (L : ℕ) (A : Finset ℕ), A.card = 5 ∧ (∀ a ∈ A, a ≤ L) ∧
    (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a < b → c < d → b - a = d - c → a = c ∧ b = d) ∧ (L : ℝ) ≤ c2)

theorem target_point : pareto_pred (6) (11) := by
  refine ⟨⟨6, {0,1,4,6}, by decide, by decide, by decide, by norm_num⟩, ?_⟩
  exact ⟨11, {0,1,4,9,11}, by decide, by decide, by decide, by norm_num⟩

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
