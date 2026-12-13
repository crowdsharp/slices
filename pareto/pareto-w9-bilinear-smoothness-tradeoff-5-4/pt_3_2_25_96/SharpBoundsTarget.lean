import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier (`pareto-w9-bilinear-smoothness-tradeoff-5-4`): Trade-off between primal weight `mu` and dual weight `lam`
    in the multi-edge bilinear congestion inequality `∑ (5) x_e y_e ≤ (4) (lam ∑ y_e² + mu ∑ x_e²)`. -/
def pareto_pred (mu lam : ℝ) : Prop :=
  0 < mu ∧ 0 < lam ∧ ∀ (m : ℕ) (x y : Fin m → ℝ),
    (∑ e : Fin m, (5 : ℝ) * x e * y e) ≤
      (4 : ℝ) * (lam * (∑ e : Fin m, (y e) ^ 2) + mu * (∑ e : Fin m, (x e) ^ 2))

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem exact_frontier (mu lam : ℝ) :
    pareto_pred mu lam ↔ 0 < mu ∧ 0 < lam ∧ (25 : ℝ) / 64 ≤ mu * lam := by
  constructor
  · rintro ⟨hmu, hlam, h⟩
    refine ⟨hmu, hlam, ?_⟩
    have hh := h 1 (fun _ => (5 : ℝ) / (8 * mu)) (fun _ => 1)
    simp only [Fin.sum_univ_one, mul_one, one_pow] at hh
    have heq :
        ((4 : ℝ) * (lam + mu * ((5 : ℝ) / (8 * mu)) ^ 2) -
          (5 : ℝ) * ((5 : ℝ) / (8 * mu))) * mu =
          (4 : ℝ) * (mu * lam - (25 : ℝ) / 64) := by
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
      0 ≤ (4 : ℝ) * (mu * x e - (5 : ℝ) / 8 * y e) ^ 2 +
          (4 : ℝ) * ((mu * lam - (25 : ℝ) / 64) * (y e) ^ 2) := by
        exact add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
          (mul_nonneg (by norm_num) (mul_nonneg (sub_nonneg.mpr h) (sq_nonneg _)))
      _ = _ := by ring

theorem target_point : pareto_pred (3 / 2) (25 / 96) := by
  rw [exact_frontier]
  norm_num
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
