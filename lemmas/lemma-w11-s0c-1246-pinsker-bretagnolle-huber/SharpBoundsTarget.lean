/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_1246_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_1246_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-1246-pinsker-bretagnolle-huber`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-1246-pinsker-bretagnolle-huber/ (exclude .lake/) -/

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

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-1246-pinsker-bretagnolle-huber`) feeding `summit-pinsker-bretagnolle-huber` (Pinsker's KL-to-Total-Variation Inequality (TV(P, Q)² ≤ ½ D_KL(P ‖ Q))):
    Two-Bin Sedrakyan Information-Pooling Convexity Lemma (Weights (43, 30)) -/
def w11_s0c_1246_spec : Prop :=
  ∀ (n : ℕ) (a₁ a₂ b₁ b₂ : Fin n → ℝ),
    (∀ i : Fin n, 0 < b₁ i ∧ 0 < b₂ i) →
    (∑ i : Fin n, ((43 : ℝ) * (a₁ i + a₂ i)) ^ 2 / ((30 : ℝ) * (b₁ i + b₂ i))) ≤
      (∑ i : Fin n, (((43 : ℝ) * a₁ i) ^ 2 / ((30 : ℝ) * b₁ i) + ((43 : ℝ) * a₂ i) ^ 2 / ((30 : ℝ) * b₂ i)))

theorem target_lemma : w11_s0c_1246_spec := by
  intro n a₁ a₂ b₁ b₂ hb
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨h₁, h₂⟩ := hb i
  have h₁₂ := add_pos h₁ h₂
  have h₀ : 0 ≤ (a₁ i * b₂ i - a₂ i * b₁ i)^2 := sq_nonneg _
  field_simp
  nlinarith [h₀]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
