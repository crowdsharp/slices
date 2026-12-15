import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier (`pareto-w10-cournot-cost-vs-surplus-n18-d4`): Quadratic production-cost coefficient `gam` vs. industry surplus ceiling `wel_c`
    for `18` firms under demand slope `4`. -/
def pareto_pred (gam wel_c : ℝ) : Prop :=
  0 < gam ∧ 0 < wel_c ∧ ∀ q : Fin 18 → ℝ,
    (∑ i : Fin 18, q i) - ((4 : ℝ) / 2) * (∑ i : Fin 18, q i) ^ 2 - (gam / 2) * (∑ i : Fin 18, (q i) ^ 2) ≤ wel_c

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (3/4) (12/97) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro q
  have hcentered :
      (∑ i, (q i - (4/291 : ℝ))^2) =
        (∑ i, (q i)^2) - (2 * (4/291 : ℝ)) * (∑ i, q i) + (18 : ℝ) * (4/291 : ℝ)^2 := by
    calc
      _ = ∑ i, ((q i)^2 - (2 * (4/291 : ℝ)) * q i + (4/291 : ℝ)^2) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num
  have hlocal : 0 ≤ ∑ i, (q i - (4/291 : ℝ))^2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [hcentered] at hlocal
  nlinarith only [hlocal, sq_nonneg ((∑ i, q i) - (24/97 : ℝ))]

theorem lower_bound_for_any_valid_surplus (C : ℝ) (h : pareto_pred (3/4) C) : (12/97 : ℝ) ≤ C := by
  have hv := h.2.2 (fun _ => (4/291 : ℝ))
  norm_num [Finset.sum_const, nsmul_eq_mul] at hv
  exact hv

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
#print axioms CrowdSharp.Pareto.lower_bound_for_any_valid_surplus
