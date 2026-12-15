import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (gam wel_c : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-w10-cournot-cost-vs-surplus-n14-d5`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier (`pareto-w10-cournot-cost-vs-surplus-n14-d5`): Quadratic production-cost coefficient `gam` vs. industry surplus ceiling `wel_c`
    for `14` firms under demand slope `5`. -/
def pareto_pred (gam wel_c : ℝ) : Prop :=
  0 < gam ∧ 0 < wel_c ∧ ∀ q : Fin 14 → ℝ,
    (∑ i : Fin 14, q i) - ((5 : ℝ) / 2) * (∑ i : Fin 14, q i) ^ 2 - (gam / 2) * (∑ i : Fin 14, (q i) ^ 2) ≤ wel_c

theorem target_point : pareto_pred (1) (7/71) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro q
  let S : ℝ := ∑ i : Fin 14, q i
  have he : (∑ i : Fin 14, (q i - (1/71 : ℝ))^2) =
      (∑ i : Fin 14, (q i)^2) - (2/71 : ℝ)*S + (14/5041 : ℝ) := by
    calc
      _ = ∑ i : Fin 14, ((q i)^2 - (2/71 : ℝ)*q i + (1/5041 : ℝ)) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        simp only [S, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num
  have hs : 0 ≤ ∑ i : Fin 14, (q i - (1/71 : ℝ))^2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  rw [he] at hs
  change S - ((5 : ℝ)/2) * S^2 - (1/2 : ℝ)*(∑ i : Fin 14, (q i)^2) ≤ (7/71 : ℝ)
  nlinarith only [hs, sq_nonneg (S - (14/71 : ℝ))]

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
