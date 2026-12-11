import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fintype.Fin

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (x y : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-b83-dim-vs-cfl-heat`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Dimension d vs. Explicit FTCS Heat CFL Limit 1/(2d) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  1 ≤ x ∧ 0 < y ∧ ∃ (d : ℕ), 1 ≤ d ∧ x ≤ (d : ℝ) ∧ ∀ θ : Fin d → ℝ, |1 - 4 * y * ∑ i : Fin d, (Real.sin (θ i / 2)) ^ 2| ≤ 1

theorem target_point : pareto_pred (8) (1/16) := by
  refine ⟨by norm_num,by norm_num,8,by decide,by norm_num,?_⟩
  intro θ
  have hs : (∑ i : Fin 8, Real.sin (θ i/2)^2) ≤ 8 := calc
    _ ≤ ∑ _ : Fin 8, (1:ℝ) :=
      Finset.sum_le_sum fun i _ => (sq_le_one_iff_abs_le_one _).2 (Real.abs_sin_le_one _)
    _ = _ := by norm_num
  have hn : 0 ≤ ∑ i : Fin 8, Real.sin (θ i/2)^2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  exact abs_le.mpr ⟨by linarith only [hs],by linarith only [hn]⟩

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
