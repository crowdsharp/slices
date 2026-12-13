import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (sig_max mse_c : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-w12-ridge-noise-vs-mse-signal-27`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier (`pareto-w12-ridge-noise-vs-mse-signal-27`): Tolerated aggregate noise energy `sig_max` (larger tolerates noisier observations)
    vs. minimax linear-shrinkage MSE ceiling `mse_c` (smaller estimation error) at signal norm budget B² = `27`. -/
def pareto_pred (sig_max mse_c : ℝ) : Prop :=
  0 < sig_max ∧ 0 < mse_c ∧ ∃ w : ℝ, ∀ (d n : ℕ) (θ : Fin d → ℝ) (prob : Fin n → ℝ) (ξ : Fin n → Fin d → ℝ),
    (∑ i : Fin d, (θ i) ^ 2) ≤ (27 : ℝ) →
    (∀ s : Fin n, 0 ≤ prob s) → (∑ s : Fin n, prob s) = 1 →
    (∀ i : Fin d, (∑ s : Fin n, prob s * ξ s i) = 0) →
    (∑ s : Fin n, prob s * (∑ i : Fin d, (ξ s i) ^ 2)) ≤ sig_max →
    (∑ s : Fin n, prob s * (∑ i : Fin d, (w * (θ i + ξ s i) - θ i) ^ 2)) ≤ mse_c

theorem target_point : pareto_pred (27) (27/2) := by
  refine ⟨by norm_num, by norm_num, 1/2, ?_⟩
  intro d n theta prob xi htheta _ hm hzero hnoise
  have hcross : (∑ s : Fin n, prob s * (∑ i : Fin d, theta i * xi s i)) = 0 := by
    calc
      _ = ∑ i : Fin d, theta i * (∑ s : Fin n, prob s * xi s i) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro s _
        ring
      _ = _ := by simp only [hzero, mul_zero, Finset.sum_const_zero]
  have hval : (∑ s : Fin n, prob s * (∑ i : Fin d, ((1/2 : ℝ) * (theta i + xi s i) - theta i)^2)) =
      (1/4 : ℝ) * (∑ i : Fin d, (theta i)^2) +
      (1/4 : ℝ) * (∑ s : Fin n, prob s * (∑ i : Fin d, (xi s i)^2)) := by
    calc
      _ = ∑ s : Fin n, ((1/4 : ℝ) * (prob s * (∑ i : Fin d, (theta i)^2)) +
          (1/4 : ℝ) * (prob s * (∑ i : Fin d, (xi s i)^2)) -
          (1/2 : ℝ) * (prob s * (∑ i : Fin d, theta i * xi s i))) := by
        apply Finset.sum_congr rfl
        intro s _
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.sum_mul, hm, one_mul, hcross, mul_zero, sub_zero]
  rw [hval]
  linarith only [htheta, hnoise]

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
