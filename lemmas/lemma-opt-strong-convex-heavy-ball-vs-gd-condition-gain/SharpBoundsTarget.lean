/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-opt-strong-convex-heavy-ball-vs-gd-condition-gain/ -/

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith.Frontend

/-!
# Accelerated √κ Condition-Number Step Gain Over Unaccelerated κ ((√κ − 1)/(√κ + 1) < (κ − 1)/(κ + 1) For All √κ > 1!)
CrowdSharp Stage 0 structural lemma `lemma-opt-strong-convex-heavy-ball-vs-gd-condition-gain` feeding `summit-nesterov-accelerated-gradient`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-opt-strong-convex-heavy-ball-vs-gd-condition-gain`. -/
def lemma_statement : Prop :=
  ∀ sk : ℝ, 1 < sk → (sk - 1) / (sk + 1) < (sk ^ 2 - 1) / (sk ^ 2 + 1)

theorem target_lemma : lemma_statement := by
  intro sk hsk
  have hp : 0 < sk + 1 := by linarith
  have hq : 0 < sk ^ 2 + 1 := by nlinarith [sq_nonneg sk]
  apply (div_lt_div_iff₀ hp hq).mpr
  have hg : 0 < sk * (sk - 1) := mul_pos (by linarith) (by linarith)
  nlinarith only [hg]

end SharpBounds

#print axioms SharpBounds.target_lemma
