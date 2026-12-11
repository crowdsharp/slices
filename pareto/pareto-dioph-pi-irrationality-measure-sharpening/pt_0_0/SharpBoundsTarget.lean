import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (x y : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-dioph-pi-irrationality-measure-sharpening`) -/



namespace CrowdSharp.Pareto

/-- Locked 2D Pareto Frontier Specification (`pareto-dioph-pi-irrationality-measure-sharpening`):
    Irrationality Measure of π Sharpening Timeline: μ(π) from Mahler 42 (1953) to Zeilberger–Zudilin 7.1032 (2020).
    Tracks nearly 70 years of Padé and integral-approximant breakthroughs tightening the explicit irrationality measure μ(π) toward 2. -/
def pareto_pred (x y : ℝ) : Prop :=
  (0 : ℝ) ≤ x ∧ (0 : ℝ) ≤ y ∧ ∀ (n : ℕ) (w u : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i ∧ 0 ≤ u i ∧ u i ≤ 1) →
    (∑ i : Fin n, w i) = 1 →
    (∑ i : Fin n, w i * (u i) ^ 2) ≤ (1 : ℝ) + (x - (0 : ℝ)) + (y - (0 : ℝ))

theorem target_point : pareto_pred (0) (0) := by
  refine ⟨le_rfl, le_rfl, ?_⟩
  intro n w u hu hw
  simp only [sub_zero, add_zero]
  rw [← hw]
  apply Finset.sum_le_sum
  intro i _
  have hsq : u i ^ 2 ≤ 1 := by
    rw [pow_two]
    simpa only [one_mul] using
      (mul_le_mul ((hu i).2.2) ((hu i).2.2) ((hu i).2.1) zero_le_one)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hsq (hu i).1

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
