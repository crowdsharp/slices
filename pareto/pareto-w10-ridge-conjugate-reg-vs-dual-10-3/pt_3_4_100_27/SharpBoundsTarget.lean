import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier (`pareto-w10-ridge-conjugate-reg-vs-dual-10-3`): Trade-off between quadratic step regularizer `reg_lam`
    and dual gradient-norm bound `dual_c` at coupling slope `10/3`. -/
def pareto_pred (reg_lam dual_c : ℝ) : Prop :=
  0 < reg_lam ∧ 0 < dual_c ∧ ∀ (d : ℕ) (g s : Fin d → ℝ),
    -dual_c * (∑ i : Fin d, (g i) ^ 2) ≤ ((10 : ℝ) / (3 : ℝ)) * (∑ i : Fin d, g i * s i) + reg_lam * (∑ i : Fin d, (s i) ^ 2)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (3/4) (100/27) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro d g s
  have hs : 0 ≤ (3/4 : ℝ) * (∑ i, (s i + (20/9 : ℝ) * g i)^2) :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hform :
      (3/4 : ℝ) * (∑ i, (s i + (20/9 : ℝ) * g i)^2) =
        (10/3 : ℝ) * (∑ i, g i * s i) + (3/4 : ℝ) * (∑ i, (s i)^2) + (100/27 : ℝ) * (∑ i, (g i)^2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hform] at hs
  linarith only [hs]

theorem lower_bound_for_any_valid_offset (C : ℝ) (h : pareto_pred (3/4) C) : (100/27 : ℝ) ≤ C := by
  have hw := h.2.2 1 (fun _ => 1) (fun _ => -(20/9 : ℝ))
  norm_num [Fin.sum_univ_one] at hw
  linarith only [hw]

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
#print axioms CrowdSharp.Pareto.lower_bound_for_any_valid_offset
