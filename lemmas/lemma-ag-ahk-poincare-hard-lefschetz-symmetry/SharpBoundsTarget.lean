/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-ag-ahk-poincare-hard-lefschetz-symmetry`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-ag-ahk-poincare-hard-lefschetz-symmetry/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Matroid Chow-Ring Poincaré Duality & Unimodal Peak Symmetry (0 ≤ k ≤ r − k ⇒ k ≤ r / 2)
CrowdSharp Stage 0 structural lemma `lemma-ag-ahk-poincare-hard-lefschetz-symmetry` feeding `summit-adiprasito-huh-katz-matroid-hodge`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-ag-ahk-poincare-hard-lefschetz-symmetry`. -/
def lemma_statement : Prop :=
  ∀ k r : ℝ, 0 ≤ k → k ≤ r - k → k ≤ r / 2

theorem target_lemma : lemma_statement := by
  intro k r _ h
  linarith only [h]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_lemma
