/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-erg-poonen-9-preperiodic-tree-count`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-erg-poonen-9-preperiodic-tree-count/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Poonen's Rational Quadratic Preperiodic Graph Bound (Max Cycle 3 + Preimage Binary Branches: 3 + 3 + 2 + 1 = 9 Total Points in ℙ¹(ℚ) Including ∞!)
CrowdSharp Stage 0 structural lemma `lemma-erg-poonen-9-preperiodic-tree-count` feeding `summit-morton-silverman-arithmetic-dynamics`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-erg-poonen-9-preperiodic-tree-count`. -/
def lemma_statement : Prop :=
  ((3 : ℝ) + 3 + 2 + 1 = 9) ∧ ((9 : ℝ) - 1 = 8)

theorem target_lemma : lemma_statement := by
  norm_num [lemma_statement]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_lemma
