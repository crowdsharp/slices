import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-opt-wigner-semicircle-variance-edge-2`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-opt-wigner-semicircle-variance-edge-2/ (exclude .lake/) -/



/-!
# Wigner Semicircle Support [−2σ, 2σ] Width 4σ vs. Marchenko–Pastur Singular-Value Square [0, (2σ)²] = [0, 4] at σ = 1
CrowdSharp Stage 0 structural lemma `lemma-opt-wigner-semicircle-variance-edge-2` feeding `summit-w8-tracy-widom-gue-edge`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-opt-wigner-semicircle-variance-edge-2`. -/
def lemma_statement : Prop :=
  ∀ s : ℝ, 0 < s → (2 * s - (-2 * s) = 4 * s) ∧ ((2 * s) ^ 2 = 4 * s ^ 2)

theorem target_lemma : lemma_statement := by
  intro s _
  constructor <;> ring

end SharpBounds


namespace CrowdSharp.Lemmas

theorem target_lemma : SharpBounds.lemma_statement := SharpBounds.target_lemma

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
