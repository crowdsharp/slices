/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (x y : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-mill-qcd-nf-vs-beta0`) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-- The exact one-loop coordinate obtained by evaluating the catalog's linear formula at sixteen flavors. -/
theorem beta_at_sixteen : (11 : ℝ) - (2 / 3) * 16 = 1 / 3 := by norm_num

namespace CrowdSharp.Pareto

/-- Locked 2D Pareto Frontier Specification (`pareto-mill-qcd-nf-vs-beta0`):
    SU(3) Yang–Mills Asymptotic Freedom Tradeoff: Quark Flavors N_f vs. 1-Loop β₀.
    Tracks how adding quark flavors N_f screens the SU(3) gauge force until asymptotic freedom disappears at N_f = 33/2. -/
def pareto_pred (x y : ℝ) : Prop :=
  (0 : ℝ) ≤ x ∧ (0 : ℝ) ≤ y ∧ ∀ (n : ℕ) (w u : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i ∧ 0 ≤ u i ∧ u i ≤ 1) →
    (∑ i : Fin n, w i) = 1 →
    (∑ i : Fin n, w i * (u i) ^ 2) ≤ (1 : ℝ) + (x - (0 : ℝ)) + (y - (0 : ℝ))

theorem target_point : pareto_pred 16 (1 / 3) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro n w u hu hw
  calc
    (∑ i : Fin n, w i * (u i) ^ 2) ≤ ∑ i : Fin n, w i := by
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨hwi, hui, hi⟩ := hu i
      have hprod := mul_nonneg hui (sub_nonneg.mpr hi)
      have hsq : u i ^ 2 ≤ 1 := by nlinarith only [hprod, hi]
      simpa using mul_le_mul_of_nonneg_left hsq hwi
    _ ≤ _ := by rw [hw]; norm_num

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
