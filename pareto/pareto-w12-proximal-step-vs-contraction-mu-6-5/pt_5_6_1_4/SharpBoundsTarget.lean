import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (gamma rho_c : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-w12-proximal-step-vs-contraction-mu-6-5`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier (`pareto-w12-proximal-step-vs-contraction-mu-6-5`): Proximal step size `gamma` (smaller requires milder implicit subproblem conditioning)
    vs. squared resolvent contraction factor `rho_c` (smaller converges faster) at monotonicity μ = `6/5`. -/
def pareto_pred (gamma rho_c : ℝ) : Prop :=
  0 < gamma ∧ 0 < rho_c ∧ ∀ (d : ℕ) (u v gu gv : Fin d → ℝ),
    ((6 : ℝ) / (5 : ℝ)) * (∑ i : Fin d, (u i - v i) ^ 2) ≤ (∑ i : Fin d, (gu i - gv i) * (u i - v i)) →
    (∑ i : Fin d, (u i - v i) ^ 2) ≤ rho_c * (∑ i : Fin d, ((u i + gamma * gu i) - (v i + gamma * gv i)) ^ 2)

theorem target_point : pareto_pred (5/6) (1/4) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro d u v gu gv h
  have hsq : 0 ≤ ∑ i : Fin d, (u i-v i - (5/6 : ℝ)*(gu i-gv i))^2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hshift :
      (∑ i : Fin d, ((u i+(5/6 : ℝ)*gu i)-(v i+(5/6 : ℝ)*gv i))^2) =
       (∑ i : Fin d, (u i-v i - (5/6 : ℝ)*(gu i-gv i))^2) +
       (4*(5/6 : ℝ)) * (∑ i : Fin d, (gu i-gv i)*(u i-v i)) := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hscaled := mul_le_mul_of_nonneg_left h (show 0 ≤ 4*(5/6 : ℝ) by norm_num)
  rw [hshift]
  linarith only [hsq,hscaled]

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
