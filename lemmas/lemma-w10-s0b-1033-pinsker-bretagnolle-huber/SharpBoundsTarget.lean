/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_s0b_1033_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_s0b_1033_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-s0b-1033-pinsker-bretagnolle-huber`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-s0b-1033-pinsker-bretagnolle-huber/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-1033-pinsker-bretagnolle-huber`) feeding `summit-pinsker-bretagnolle-huber` (Pinsker's KL-to-Total-Variation Inequality (TV(P, Q)² ≤ ½ D_KL(P ‖ Q))):
    Weighted Symmetric Triangular-to-Quadratic Likelihood Identity (Parameters (9, 4)) -/
def w10_s0b_1033_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ u i ∧ 0 ≤ v i) →
    (∑ i : Fin n, ((9 : ℝ) * u i - (4 : ℝ) * v i) ^ 2) ≤
      (∑ i : Fin n, ((9 : ℝ) * u i + (4 : ℝ) * v i) * |(9 : ℝ) * u i - (4 : ℝ) * v i|)

theorem target_lemma : w10_s0b_1033_spec := by
  intro n u v huv
  apply Finset.sum_le_sum
  intro i _
  have hp : 0 ≤ 9 * u i := mul_nonneg (by norm_num) (huv i).1
  have hq : 0 ≤ 4 * v i := mul_nonneg (by norm_num) (huv i).2
  have h : |9 * u i - 4 * v i| ≤ 9 * u i + 4 * v i :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  rw [← sq_abs, pow_two]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
