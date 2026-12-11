import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (c1 c2 : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `par-b73-singer-7-vs-13`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Singer Difference Set Coverage Frontier: ZMod 7 (c₁) vs. ZMod 13 (c₂) -/
noncomputable def pareto_pred (c1 c2 : ℝ) : Prop :=
  (∃ D : Finset (ZMod 7), D.card = 3 ∧ c1 ≤ ((((D.product D).filter (fun p => p.1 ≠ p.2)).image (fun p => p.1 - p.2)).card : ℝ)) ∧ (∃ D : Finset (ZMod 13), D.card = 4 ∧ c2 ≤ ((((D.product D).filter (fun p => p.1 ≠ p.2)).image (fun p => p.1 - p.2)).card : ℝ))

theorem target_point : pareto_pred (6) (12) := by
  constructor
  · refine ⟨{0,1,3},by decide,?_⟩
    have h : (((({0,1,3} : Finset (ZMod 7)).product {0,1,3}).filter
      (fun p => p.1 ≠ p.2)).image (fun p => p.1 - p.2)).card = 6 := by decide
    rw [h]
    norm_num
  · refine ⟨{0,1,3,9},by decide,?_⟩
    have h : (((({0,1,3,9} : Finset (ZMod 13)).product {0,1,3,9}).filter
      (fun p => p.1 ≠ p.2)).image (fun p => p.1 - p.2)).card = 12 := by decide
    rw [h]
    norm_num

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
