/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-ag-abundance-threefold-kodaira-cases-four`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-ag-abundance-threefold-kodaira-cases-four/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Miyaoka–Kawamata 3-Fold Abundance Exhaustion Across All 4 Numerical Kodaira Cases ν(X) ∈ {0, 1, 2, 3}
CrowdSharp Stage 0 structural lemma `lemma-ag-abundance-threefold-kodaira-cases-four` feeding `summit-abundance-conjecture-birational`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-ag-abundance-threefold-kodaira-cases-four`. -/
def lemma_statement : Prop :=
  ∀ nu : ℝ, (nu = 0 ∨ nu = 1 ∨ nu = 2 ∨ nu = 3) → 0 ≤ nu ∧ nu ≤ 3

theorem target_lemma : lemma_statement := by
  intro v hv
  rcases hv with rfl | rfl | rfl | rfl <;> norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_lemma
