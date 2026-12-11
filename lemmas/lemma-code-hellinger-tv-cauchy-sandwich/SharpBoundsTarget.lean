import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-code-hellinger-tv-cauchy-sandwich`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-code-hellinger-tv-cauchy-sandwich/ (exclude .lake/) -/



/-!
# Le Cam–Kraft Hellinger-to-Total-Variation Algebraic Core (H² ≤ TV ≤ √2 · H · √(1 − H²/2))
CrowdSharp Stage 0 structural lemma `lemma-code-hellinger-tv-cauchy-sandwich` feeding `summit-shannon-entropy-divergences`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-code-hellinger-tv-cauchy-sandwich`. -/
def lemma_statement : Prop :=
  ∀ h2 : ℝ, 0 ≤ h2 → h2 ≤ 1 → h2 ^ 2 ≤ h2 * (2 - h2)

theorem target_lemma : lemma_statement := by
  intro h hl hu
  nlinarith [mul_nonneg hl (sub_nonneg.mpr hu)]

end SharpBounds


namespace CrowdSharp.Lemmas

theorem target_lemma : SharpBounds.lemma_statement := SharpBounds.target_lemma

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
