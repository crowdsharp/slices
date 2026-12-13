import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (beta_max poa_c : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-w12-wardrop-congestion-slope-vs-poa-base-77`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier (`pareto-w12-wardrop-congestion-slope-vs-poa-base-77`): Congestion slope cap `beta_max` (larger admits steeper peak-load delays relative to base `77`)
    vs. guaranteed Wardrop Price of Anarchy `poa_c` (smaller routing inefficiency). -/
def pareto_pred (beta_max poa_c : ℝ) : Prop :=
  0 < beta_max ∧ 0 < poa_c ∧ ∀ (n : ℕ) (a b x y : Fin n → ℝ),
    (∀ e : Fin n, 0 ≤ a e ∧ 0 ≤ b e ∧ 0 ≤ x e ∧ 0 ≤ y e ∧ (77 : ℝ) * b e * x e ≤ beta_max * a e) →
    (∑ e : Fin n, (a e + b e * x e) * x e) ≤ (∑ e : Fin n, (a e + b e * x e) * y e) →
    (∑ e : Fin n, (a e + b e * x e) * x e) ≤ poa_c * (∑ e : Fin n, (a e + b e * y e) * y e)

theorem target_point : pareto_pred (77) (8/7) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro n a b x y h hVI
  have hsmooth : (∑ i : Fin n, (a i + b i*x i)*y i) ≤
      (∑ i : Fin n, (a i + b i*y i)*y i) + (1/4 : ℝ)*(∑ i : Fin n, b i*(x i)^2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    nlinarith only [mul_nonneg (h i).2.1 (sq_nonneg (x i-2*y i))]
  have hcal : (154 : ℝ)*(∑ i : Fin n, b i*(x i)^2) ≤
      (77 : ℝ)*(∑ i : Fin n, (a i+b i*x i)*x i) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    nlinarith only [mul_le_mul_of_nonneg_right (h i).2.2.2.2 (h i).2.2.1]
  nlinarith only [hVI, hsmooth, hcal]

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
