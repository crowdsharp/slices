import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier (`pareto-w9-bilinear-smoothness-tradeoff-13-6`): Trade-off between primal weight `mu` and dual weight `lam`
    in the multi-edge bilinear congestion inequality `∑ (13) x_e y_e ≤ (6) (lam ∑ y_e² + mu ∑ x_e²)`. -/
def pareto_pred (mu lam : ℝ) : Prop :=
  0 < mu ∧ 0 < lam ∧ ∀ (m : ℕ) (x y : Fin m → ℝ),
    (∑ e : Fin m, (13 : ℝ) * x e * y e) ≤
      (6 : ℝ) * (lam * (∑ e : Fin m, (y e) ^ 2) + mu * (∑ e : Fin m, (x e) ^ 2))

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (3/4) (169/108) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro m x y
  have nonneg : 0 ≤ (9/2 : ℝ) * (∑ i, (x i - (13/9 : ℝ) * y i)^2) :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have balance :
      (9/2 : ℝ) * (∑ i, (x i - (13/9 : ℝ) * y i)^2) =
        (6 : ℝ) * ((169/108 : ℝ) * (∑ i, (y i)^2) + (3/4 : ℝ) * (∑ i, (x i)^2)) -
          (∑ i, (13 : ℝ) * x i * y i) := by
    simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [balance] at nonneg
  exact sub_nonneg.mp nonneg

theorem lower_bound_for_any_valid_dual (C : ℝ) (h : pareto_pred (3/4) C) : (169/108 : ℝ) ≤ C := by
  have hv := h.2.2 1 (fun _ => (13/9 : ℝ)) (fun _ => 1)
  norm_num [Fin.sum_univ_one] at hv
  linarith only [hv]

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
#print axioms CrowdSharp.Pareto.lower_bound_for_any_valid_dual
