import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_kl_log_sum_nonneg_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_kl_log_sum_nonneg_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-kl-log-sum-nonneg`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-kl-log-sum-nonneg/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Gibbs's Inequality: D_KL(P ‖ Q) ≥ 0 -/
noncomputable def lemma_kl_log_sum_nonneg_spec : Prop :=
  ∀ (n : ℕ) (p q : Fin n → ℝ),
    (∀ i, 0 < p i) → (∀ i, 0 < q i) →
    (∑ i : Fin n, p i) = 1 → (∑ i : Fin n, q i) = 1 →
    0 ≤ ∑ i : Fin n, p i * Real.log (p i / q i)

theorem target_lemma : lemma_kl_log_sum_nonneg_spec := by
  intro n p q hp hq hpsum hqsum
  have h (i : Fin n) : p i - q i ≤ p i * Real.log (p i / q i) := by
    have hlog := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hq i) (hp i))) (hp i).le
    rw [mul_sub, mul_one, mul_div_cancel₀ (q i) (hp i).ne'] at hlog
    rw [Real.log_div (hq i).ne' (hp i).ne'] at hlog
    rw [Real.log_div (hp i).ne' (hq i).ne']
    linarith
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  simpa only [Finset.sum_sub_distrib, hpsum, hqsum, sub_self] using hs

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
