import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier (`pareto-w10-cournot-cost-vs-surplus-n7-d1`): Quadratic production-cost coefficient `gam` vs. industry surplus ceiling `wel_c`
    for `7` firms under demand slope `1`. -/
def pareto_pred (gam wel_c : ℝ) : Prop :=
  0 < gam ∧ 0 < wel_c ∧ ∀ q : Fin 7 → ℝ,
    (∑ i : Fin 7, q i) - ((1 : ℝ) / 2) * (∑ i : Fin 7, q i) ^ 2 - (gam / 2) * (∑ i : Fin 7, (q i) ^ 2) ≤ wel_c

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (3/4) (14/31) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro q
  have hcentered :
      (∑ i, (q i - (4/31 : ℝ))^2) =
        (∑ i, (q i)^2) - (2 * (4/31 : ℝ)) * (∑ i, q i) + (7 : ℝ) * (4/31 : ℝ)^2 := by
    calc
      _ = ∑ i, ((q i)^2 - (2 * (4/31 : ℝ)) * q i + (4/31 : ℝ)^2) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num
  have hlocal : 0 ≤ ∑ i, (q i - (4/31 : ℝ))^2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [hcentered] at hlocal
  nlinarith only [hlocal, sq_nonneg ((∑ i, q i) - (28/31 : ℝ))]

theorem lower_bound_for_any_valid_surplus (C : ℝ) (h : pareto_pred (3/4) C) : (14/31 : ℝ) ≤ C := by
  have hv := h.2.2 (fun _ => (4/31 : ℝ))
  norm_num [Finset.sum_const, nsmul_eq_mul] at hv
  exact hv

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
#print axioms CrowdSharp.Pareto.lower_bound_for_any_valid_surplus
