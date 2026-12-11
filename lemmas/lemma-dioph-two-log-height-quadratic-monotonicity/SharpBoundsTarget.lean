/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-dioph-two-log-height-quadratic-monotonicity/ -/

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Ring.Pow

/-!
# Two-Logarithm Quadratic Height Monotonicity: 0 < b₁ ≤ b₂ ∧ C > 0 ⟹ C b₁² ≤ C b₂²
CrowdSharp Structural Lemma `lemma-dioph-two-log-height-quadratic-monotonicity` (Diophantine & Transcendence — `summit-effective-baker-two-logs`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-dioph-two-log-height-quadratic-monotonicity`. -/
def dioph_two_log_height_quadratic_monotonicity : Prop :=
  ∀ C b₁ b₂ : ℝ, 0 ≤ C → 0 ≤ b₁ → b₁ ≤ b₂ → C * b₁ ^ 2 ≤ C * b₂ ^ 2

theorem target_lemma : dioph_two_log_height_quadratic_monotonicity := by
  intro C b₁ b₂ hC hb₁ hle
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb₁ hle 2) hC

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
