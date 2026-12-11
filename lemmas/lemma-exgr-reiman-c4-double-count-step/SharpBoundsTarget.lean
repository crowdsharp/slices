import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-exgr-reiman-c4-double-count-step/ -/



/-!
# Reiman C₄-Free Double-Counting Inequality: e ≤ n/4 · (1 + √(4n − 3)) Implies 2e(2e − n) ≤ n²(n − 1)
CrowdSharp Structural Lemma `lemma-exgr-reiman-c4-double-count-step` (Extremal & Ramsey Graph Theory — `summit-turan-zarankiewicz-c4`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-exgr-reiman-c4-double-count-step`. -/
def exgr_reiman_c4_double_count_step : Prop :=
  ∀ n d : ℝ, 0 < n → (n * (d * (d - 1) / 2) ≤ n * (n - 1) / 2 ↔ d * (d - 1) ≤ n - 1)

theorem target_lemma : exgr_reiman_c4_double_count_step := by
  intro n d hn
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right (zero_lt_two : (0 : ℝ) < 2), mul_le_mul_iff_right₀ hn]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
