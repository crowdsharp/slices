import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier (`pareto-w12-proximal-step-vs-contraction-mu-5-4`): Proximal step size `gamma` (smaller requires milder implicit subproblem conditioning)
    vs. squared resolvent contraction factor `rho_c` (smaller converges faster) at monotonicity μ = `5/4`. -/
def pareto_pred (gamma rho_c : ℝ) : Prop :=
  0 < gamma ∧ 0 < rho_c ∧ ∀ (d : ℕ) (u v gu gv : Fin d → ℝ),
    ((5 : ℝ) / (4 : ℝ)) * (∑ i : Fin d, (u i - v i) ^ 2) ≤ (∑ i : Fin d, (gu i - gv i) * (u i - v i)) →
    (∑ i : Fin d, (u i - v i) ^ 2) ≤ rho_c * (∑ i : Fin d, ((u i + gamma * gu i) - (v i + gamma * gv i)) ^ 2)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (3/4) (256/961) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro d u v gu gv hmono
  have hterm (i : Fin d) :
      (31/256 : ℝ) * (u i - v i)^2 + (93/32 : ℝ) * ((gu i - gv i) * (u i - v i)) ≤ ((u i + (3/4 : ℝ) * gu i) - (v i + (3/4 : ℝ) * gv i))^2 := by
    nlinarith only [sq_nonneg ((3/4 : ℝ) * (gu i - gv i) - (15/16 : ℝ) * (u i - v i))]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hterm i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hmono' := mul_le_mul_of_nonneg_left hmono (by norm_num : 0 ≤ (93/32 : ℝ))
  nlinarith only [hsum, hmono']

theorem lower_bound_for_any_valid_contraction (C : ℝ) (hc : pareto_pred (3/4) C) : (256/961 : ℝ) ≤ C := by
  have h := hc.2.2 1 (fun _ => (1 : ℝ)) (fun _ => (0 : ℝ)) (fun _ => (5/4 : ℝ))
    (fun _ => (0 : ℝ)) (by norm_num [Fin.sum_univ_one])
  norm_num [Fin.sum_univ_one] at h
  linarith only [h]

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
#print axioms CrowdSharp.Pareto.lower_bound_for_any_valid_contraction
