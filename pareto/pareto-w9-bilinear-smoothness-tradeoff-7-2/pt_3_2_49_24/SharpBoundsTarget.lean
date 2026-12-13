import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier (`pareto-w9-bilinear-smoothness-tradeoff-7-2`): Trade-off between primal weight `mu` and dual weight `lam`
    in the multi-edge bilinear congestion inequality `∑ (7) x_e y_e ≤ (2) (lam ∑ y_e² + mu ∑ x_e²)`. -/
def pareto_pred (mu lam : ℝ) : Prop :=
  0 < mu ∧ 0 < lam ∧ ∀ (m : ℕ) (x y : Fin m → ℝ),
    (∑ e : Fin m, (7 : ℝ) * x e * y e) ≤
      (2 : ℝ) * (lam * (∑ e : Fin m, (y e) ^ 2) + mu * (∑ e : Fin m, (x e) ^ 2))

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem exact_frontier (mu lam : ℝ) :
    pareto_pred mu lam ↔ 0 < mu ∧ 0 < lam ∧ (49 : ℝ) / 16 ≤ mu * lam := by
  constructor
  · rintro ⟨hmu, hlam, h⟩
    refine ⟨hmu, hlam, ?_⟩
    have hh := h 1 (fun _ => (7 : ℝ) / (4 * mu)) (fun _ => 1)
    simp only [Fin.sum_univ_one, mul_one, one_pow] at hh
    have heq :
        ((2 : ℝ) * (lam + mu * ((7 : ℝ) / (4 * mu)) ^ 2) -
          (7 : ℝ) * ((7 : ℝ) / (4 * mu))) * mu =
          (2 : ℝ) * (mu * lam - (49 : ℝ) / 16) := by
      field_simp [hmu.ne'] <;> ring
    have hn := mul_nonneg (sub_nonneg.mpr hh) hmu.le
    rw [heq] at hn
    linarith
  · rintro ⟨hmu, hlam, h⟩
    refine ⟨hmu, hlam, ?_⟩
    intro m x y
    rw [mul_add]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro e _
    rw [← sub_nonneg]
    apply (mul_nonneg_iff_of_pos_right hmu).mp
    calc
      0 ≤ (2 : ℝ) * (mu * x e - (7 : ℝ) / 4 * y e) ^ 2 +
          (2 : ℝ) * ((mu * lam - (49 : ℝ) / 16) * (y e) ^ 2) := by
        exact add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
          (mul_nonneg (by norm_num) (mul_nonneg (sub_nonneg.mpr h) (sq_nonneg _)))
      _ = _ := by ring

theorem target_point : pareto_pred (3 / 2) (49 / 24) := by
  rw [exact_frontier]
  norm_num
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
