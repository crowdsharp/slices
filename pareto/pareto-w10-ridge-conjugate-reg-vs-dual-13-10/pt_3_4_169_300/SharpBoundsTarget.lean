import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier (`pareto-w10-ridge-conjugate-reg-vs-dual-13-10`): Trade-off between quadratic step regularizer `reg_lam`
    and dual gradient-norm bound `dual_c` at coupling slope `13/10`. -/
def pareto_pred (reg_lam dual_c : ℝ) : Prop :=
  0 < reg_lam ∧ 0 < dual_c ∧ ∀ (d : ℕ) (g s : Fin d → ℝ),
    -dual_c * (∑ i : Fin d, (g i) ^ 2) ≤ ((13 : ℝ) / (10 : ℝ)) * (∑ i : Fin d, g i * s i) + reg_lam * (∑ i : Fin d, (s i) ^ 2)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (3/4) (169/300) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro d g s
  have hterm (i : Fin d) :
      -(169/300 : ℝ) * (g i)^2 ≤ (13/10 : ℝ) * (g i * s i) + (3/4 : ℝ) * (s i)^2 := by
    have h := mul_nonneg (by norm_num : (0 : ℝ) ≤ 3/4) (sq_nonneg (s i + (13/15 : ℝ) * g i))
    nlinarith only [h]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hterm i
  simpa only [Finset.mul_sum, Finset.sum_add_distrib] using hsum

theorem lower_bound_for_any_valid_dual_constant (C : ℝ) (h : pareto_pred (3/4) C) : (169/300 : ℝ) ≤ C := by
  have hx := h.2.2 1 (fun _ => (1 : ℝ)) (fun _ => (-(13/15) : ℝ))
  norm_num [Fin.sum_univ_one] at hx
  linarith only [hx]

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
#print axioms CrowdSharp.Pareto.lower_bound_for_any_valid_dual_constant
