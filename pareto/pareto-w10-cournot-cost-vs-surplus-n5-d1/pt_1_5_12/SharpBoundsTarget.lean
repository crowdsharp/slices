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
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-w10-cournot-cost-vs-surplus-n5-d1`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier (`pareto-w10-cournot-cost-vs-surplus-n5-d1`): Quadratic production-cost coefficient `gam` vs. industry surplus ceiling `wel_c`
    for `5` firms under demand slope `1`. -/
def pareto_pred (gam wel_c : ℝ) : Prop :=
  0 < gam ∧ 0 < wel_c ∧ ∀ q : Fin 5 → ℝ,
    (∑ i : Fin 5, q i) - ((1 : ℝ) / 2) * (∑ i : Fin 5, q i) ^ 2 - (gam / 2) * (∑ i : Fin 5, (q i) ^ 2) ≤ wel_c

theorem target_point : pareto_pred (1) (5/12) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro q
  let S : ℝ := ∑ i : Fin 5, q i
  have he : (∑ i : Fin 5, (q i - (1/6 : ℝ))^2) =
      (∑ i : Fin 5, (q i)^2) - (1/3 : ℝ)*S + (5/36 : ℝ) := by
    calc
      _ = ∑ i : Fin 5, ((q i)^2 - (1/3 : ℝ)*q i + (1/36 : ℝ)) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        simp only [S, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num
  have hs : 0 ≤ ∑ i : Fin 5, (q i - (1/6 : ℝ))^2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  rw [he] at hs
  change S - ((1 : ℝ)/2) * S^2 - (1/2 : ℝ)*(∑ i : Fin 5, (q i)^2) ≤ (5/12 : ℝ)
  nlinarith only [hs, sq_nonneg (S - (5/6 : ℝ))]

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
