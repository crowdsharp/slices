/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-erg-ivrii-period2-billiard-diameter-chords`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-erg-ivrii-period2-billiard-diameter-chords/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# 2-Periodic Billiard Bounces Measure Zero on Non-Constant-Width / Non-Focal Boundaries (2-Bounce Action L(q₁, q₂) = 2|q₁ − q₂|)
CrowdSharp Stage 0 structural lemma `lemma-erg-ivrii-period2-billiard-diameter-chords` feeding `summit-ivrii-periodic-billiard-orbits`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-erg-ivrii-period2-billiard-diameter-chords`. -/
def lemma_statement : Prop :=
  ∀ d : ℝ, 0 < d → d + d = 2 * d ∧ 0 < 2 * d

theorem target_lemma : lemma_statement := by
  intro d hd
  constructor <;> linarith

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_lemma
