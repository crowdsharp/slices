import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier (`pareto-w9-bilinear-smoothness-tradeoff-15-8`): Trade-off between primal weight `mu` and dual weight `lam`
    in the multi-edge bilinear congestion inequality `∑ (15) x_e y_e ≤ (8) (lam ∑ y_e² + mu ∑ x_e²)`. -/
def pareto_pred (mu lam : ℝ) : Prop :=
  0 < mu ∧ 0 < lam ∧ ∀ (m : ℕ) (x y : Fin m → ℝ),
    (∑ e : Fin m, (15 : ℝ) * x e * y e) ≤
      (8 : ℝ) * (lam * (∑ e : Fin m, (y e) ^ 2) + mu * (∑ e : Fin m, (x e) ^ 2))

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (3/4) (75/64) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro m x y
  have hterm (i : Fin m) :
      (15 : ℝ)*x i*y i ≤ (8 : ℝ)*(75/64 : ℝ)*(y i)^2 + (8 : ℝ)*(3/4 : ℝ)*(x i)^2 := by
    have h := mul_nonneg (by norm_num : (0 : ℝ) ≤ 6)
      (sq_nonneg (x i - (5/4 : ℝ)*y i))
    nlinarith only [h]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  linarith only [h]

theorem lower_bound_for_any_valid_dual (C : ℝ) (hc : pareto_pred (3/4) C) :
    (75/64 : ℝ) ≤ C := by
  have h := hc.2.2 1 (fun _ => (5/4 : ℝ)) (fun _ => (1 : ℝ))
  norm_num [Fin.sum_univ_one] at h
  linarith only [h]

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
#print axioms CrowdSharp.Pareto.lower_bound_for_any_valid_dual
