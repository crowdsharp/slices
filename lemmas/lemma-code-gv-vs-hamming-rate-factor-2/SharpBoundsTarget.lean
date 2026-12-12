/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-code-gv-vs-hamming-rate-factor-2`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-code-gv-vs-hamming-rate-factor-2/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Gilbert–Varshamov 1 − H₂(δ) vs. Hamming Sphere-Packing 1 − H₂(δ/2) Factor-2 Argument Separation
CrowdSharp Stage 0 structural lemma `lemma-code-gv-vs-hamming-rate-factor-2` feeding `summit-gilbert-varshamov-linear-codes`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-code-gv-vs-hamming-rate-factor-2`. -/
def lemma_statement : Prop :=
  ∀ d : ℝ, 0 < d → d ≤ (1 : ℝ) / 2 → d / 2 < d ∧ 1 - d < 1 - d / 2

theorem target_lemma : lemma_statement := by
  intro d hd _
  constructor <;> linarith

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_lemma
