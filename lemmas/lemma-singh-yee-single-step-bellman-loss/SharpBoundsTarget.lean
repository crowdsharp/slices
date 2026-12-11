/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_singh_yee_single_step_bellman_loss/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Singh–Yee One-Step Greedy Bellman Residual Bound (V*(s) − (T_π V*)(s) ≤ 2 γ ε) (`lemma-singh-yee-single-step-bellman-loss`): Because R(s, a) cancels cleanly between a* and π(s), only the discounted next-state estimation errors +γε at π(s) and −γε at a* contribute, totaling 2γε. -/
def lemma_singh_yee_single_step_bellman_loss_spec : Prop :=
  ∀ (S : ℕ) (γ ε R_opt R_pi : ℝ) (P_opt P_pi V_star V_hat : Fin S → ℝ),
    0 ≤ γ → 0 ≤ ε →
    (∀ s', 0 ≤ P_opt s' ∧ 0 ≤ P_pi s' ∧ |V_hat s' - V_star s'| ≤ ε) →
    (∑ s', P_opt s' = 1) → (∑ s', P_pi s' = 1) →
    (R_opt + γ * ∑ s', P_opt s' * V_hat s') ≤ (R_pi + γ * ∑ s', P_pi s' * V_hat s') →
    (R_opt + γ * ∑ s', P_opt s' * V_star s') - (R_pi + γ * ∑ s', P_pi s' * V_star s') ≤ 2 * γ * ε

private theorem expectLip {S : ℕ} (p U W : Fin S → ℝ) (D : ℝ)
    (hp : ∀ s, 0 ≤ p s) (hs : ∑ s, p s = 1)
    (hD : ∀ s, |U s - W s| ≤ D) :
    |(∑ s, p s * U s) - (∑ s, p s * W s)| ≤ D := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  calc
    _ ≤ ∑ s, |p s * (U s-W s)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s, p s * D := Finset.sum_le_sum (fun s _ => by
      rw [abs_mul, abs_of_nonneg (hp s)]
      exact mul_le_mul_of_nonneg_left (hD s) (hp s))
    _ = D := by rw [← Finset.sum_mul, hs, one_mul]

theorem target_lemma : lemma_singh_yee_single_step_bellman_loss_spec := by
  intro S γ ε R_opt R_pi P_opt P_pi V_star V_hat hγ _ hp hOpt hPi hGreedy
  have h₁ := expectLip P_opt V_star V_hat ε (fun s => (hp s).1) hOpt
    (fun s => by rw [abs_sub_comm]; exact (hp s).2.2)
  have h₂ := expectLip P_pi V_hat V_star ε (fun s => (hp s).2.1) hPi
    (fun s => (hp s).2.2)
  have h₁' := mul_le_mul_of_nonneg_left (abs_le.mp h₁).2 hγ
  have h₂' := mul_le_mul_of_nonneg_left (abs_le.mp h₂).2 hγ
  linarith

#print axioms target_lemma

end CrowdSharp.Lemmas
