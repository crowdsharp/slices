/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-code-plotkin-double-counting-distance-bound`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-code-plotkin-double-counting-distance-bound/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Plotkin Large-Distance Pairwise Hamming Sum Core (2d > n ⇒ M ≤ 2d / (2d − n))
CrowdSharp Stage 0 structural lemma `lemma-code-plotkin-double-counting-distance-bound` feeding `summit-plotkin-griesmer-coding-converses`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-code-plotkin-double-counting-distance-bound`. -/
def lemma_statement : Prop :=
  ∀ m n d : ℝ, 1 ≤ m → n < 2 * d → m * (m - 1) * d ≤ m ^ 2 * (n / 2) → m * (2 * d - n) ≤ 2 * d

theorem target_lemma : lemma_statement := by
  intro m n d hm _ h
  apply (mul_le_mul_iff_right₀ (by linarith : 0 < m)).mp
  nlinarith only [h]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_lemma
