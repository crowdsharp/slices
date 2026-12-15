import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (sig_max mse_c : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-w12-ridge-noise-vs-mse-signal-55`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier (`pareto-w12-ridge-noise-vs-mse-signal-55`): Tolerated aggregate noise energy `sig_max` (larger tolerates noisier observations)
    vs. minimax linear-shrinkage MSE ceiling `mse_c` (smaller estimation error) at signal norm budget B² = `55`. -/
def pareto_pred (sig_max mse_c : ℝ) : Prop :=
  0 < sig_max ∧ 0 < mse_c ∧ ∃ w : ℝ, ∀ (d n : ℕ) (θ : Fin d → ℝ) (prob : Fin n → ℝ) (ξ : Fin n → Fin d → ℝ),
    (∑ i : Fin d, (θ i) ^ 2) ≤ (55 : ℝ) →
    (∀ s : Fin n, 0 ≤ prob s) → (∑ s : Fin n, prob s) = 1 →
    (∀ i : Fin d, (∑ s : Fin n, prob s * ξ s i) = 0) →
    (∑ s : Fin n, prob s * (∑ i : Fin d, (ξ s i) ^ 2)) ≤ sig_max →
    (∑ s : Fin n, prob s * (∑ i : Fin d, (w * (θ i + ξ s i) - θ i) ^ 2)) ≤ mse_c

theorem target_point : pareto_pred (55) (55/2) := by
  unfold pareto_pred
  refine ⟨by norm_num, by norm_num, 1/2, ?_⟩
  intro d n t p z ht _ hp hz hvar
  let T : ℝ := ∑ i, (t i)^2
  let V (s : Fin n) : ℝ := ∑ i, (z s i)^2
  let Q (s : Fin n) : ℝ := ∑ i, t i * z s i
  have hinner (s : Fin n) : (∑ i, ((1/2 : ℝ)*(t i+z s i)-t i)^2) =
      (1/4 : ℝ)*T + (1/4 : ℝ)*V s - (1/2 : ℝ)*Q s := by
    dsimp only [T,V,Q]
    rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hcross : (∑ s, p s * Q s) = 0 := by
    calc
      _ = ∑ s, ∑ i, t i * (p s * z s i) := by
        apply Finset.sum_congr rfl
        intro s _
        dsimp only [Q]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum,hz,mul_zero,Finset.sum_const_zero]
  calc
    _ = ∑ s, ((1/4 : ℝ)*(p s*T) + (1/4 : ℝ)*(p s*V s) - (1/2 : ℝ)*(p s*Q s)) := by
      apply Finset.sum_congr rfl
      intro s _
      rw [hinner s]
      ring
    _ = (1/4 : ℝ)*T + (1/4 : ℝ)*(∑ s, p s*V s) := by
      simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
        ← Finset.sum_mul,hp,hcross,one_mul,mul_zero,sub_zero]
    _ ≤ _ := by
      dsimp only [T,V]
      linarith only [ht,hvar]

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
