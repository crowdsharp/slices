/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-erg-ellipse-focal-reflection-conservation`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-erg-ellipse-focal-reflection-conservation/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Elliptic Billiard String/Caustic Integral Conservation (a² − c² = b² > 0 for Semi-Axes a > c ≥ 0; Circle Limit c = 0 ⇒ a = b)
CrowdSharp Stage 0 structural lemma `lemma-erg-ellipse-focal-reflection-conservation` feeding `summit-birkhoff-integrable-billiard-conjecture`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-erg-ellipse-focal-reflection-conservation`. -/
def lemma_statement : Prop :=
  ∀ a c : ℝ, 0 ≤ c → c < a → 0 < a ^ 2 - c ^ 2 ∧ (c = 0 → a ^ 2 - c ^ 2 = a ^ 2)

theorem target_lemma : lemma_statement := by
  intro a c hc hca
  refine ⟨?_, ?_⟩
  · have h := mul_pos (sub_pos.mpr hca) (show 0 < a + c by linarith)
    nlinarith only [h]
  · intro hc0
    simp [hc0]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_lemma
