/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_ptolemy_collinear_ordered_equality_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_ptolemy_collinear_ordered_equality_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-ptolemy-collinear-ordered-equality`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-ptolemy-collinear-ordered-equality/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Ordered Collinear Ptolemy Equality Lemma (x₁ ≤ x₂ ≤ x₃ ≤ x₄ in ℝ ⟹ (x₃ − x₁)(x₄ − x₂) = (x₂ − x₁)(x₄ − x₃) + (x₃ − x₂)(x₄ − x₁)) (`lemma-ptolemy-collinear-ordered-equality`): Verifies that four ordered points on a line (a degenerate circle of infinite radius) satisfy Ptolemy's inequality with exact equality. -/
def lemma_ptolemy_collinear_ordered_equality_spec : Prop :=
  ∀ x1 x2 x3 x4 : ℝ, x1 ≤ x2 → x2 ≤ x3 → x3 ≤ x4 →
    |x1 - x3| * |x2 - x4| = |x1 - x2| * |x3 - x4| + |x2 - x3| * |x1 - x4|

theorem target_lemma : lemma_ptolemy_collinear_ordered_equality_spec := by
  intro a b c d hab hbc hcd
  rw [abs_of_nonpos (sub_nonpos.mpr (hab.trans hbc)), abs_of_nonpos (sub_nonpos.mpr (hbc.trans hcd)),
    abs_of_nonpos (sub_nonpos.mpr hab), abs_of_nonpos (sub_nonpos.mpr hcd),
    abs_of_nonpos (sub_nonpos.mpr hbc), abs_of_nonpos (sub_nonpos.mpr (hab.trans (hbc.trans hcd)))]
  ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
