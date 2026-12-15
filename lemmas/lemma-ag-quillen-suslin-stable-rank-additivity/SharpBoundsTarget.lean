/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-ag-quillen-suslin-stable-rank-additivity`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-ag-quillen-suslin-stable-rank-additivity/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Projective Module Rank Additivity Under Direct Sum (P ⊕ k^s ≅ k^{r + s} ⇒ rk(P) = (r + s) − s = r ≥ 0)
CrowdSharp Stage 0 structural lemma `lemma-ag-quillen-suslin-stable-rank-additivity` feeding `summit-quillen-suslin-serre-problem`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-ag-quillen-suslin-stable-rank-additivity`. -/
def lemma_statement : Prop :=
  ∀ r s : ℝ, 0 ≤ r → (r + s) - s = r

theorem target_lemma : lemma_statement := by
  intro r s _
  ring

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_lemma
