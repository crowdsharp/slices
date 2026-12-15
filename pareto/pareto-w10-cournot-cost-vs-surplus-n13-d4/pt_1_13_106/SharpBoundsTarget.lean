import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (gam wel_c : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-w10-cournot-cost-vs-surplus-n13-d4`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier (`pareto-w10-cournot-cost-vs-surplus-n13-d4`): Quadratic production-cost coefficient `gam` vs. industry surplus ceiling `wel_c`
    for `13` firms under demand slope `4`. -/
def pareto_pred (gam wel_c : ℝ) : Prop :=
  0 < gam ∧ 0 < wel_c ∧ ∀ q : Fin 13 → ℝ,
    (∑ i : Fin 13, q i) - ((4 : ℝ) / 2) * (∑ i : Fin 13, q i) ^ 2 - (gam / 2) * (∑ i : Fin 13, (q i) ^ 2) ≤ wel_c

theorem target_point : pareto_pred (1) (13/106) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro q
  have h : (∑ i : Fin 13, q i)^2 ≤ ((13:ℕ):ℝ)*(∑ i : Fin 13, (q i)^2) := by
    simpa only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
      using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin 13 => (1:ℝ)) q
  norm_num1 at h
  nlinarith only [h, sq_nonneg ((∑ i : Fin 13, q i) - (13/53 : ℝ))]

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
