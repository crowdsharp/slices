import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-ag-riemann-roch-canonical-degree-2g-minus-2`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-ag-riemann-roch-canonical-degree-2g-minus-2/ (exclude .lake/) -/



/-!
# Riemann–Roch Canonical Self-Duality Identity (deg K_C = 2g − 2 & h⁰(K_C) − h⁰(0) = g − 1 = deg K_C + 1 − g)
CrowdSharp Stage 0 structural lemma `lemma-ag-riemann-roch-canonical-degree-2g-minus-2` feeding `summit-comm-alg-riemann-roch-brauer`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-ag-riemann-roch-canonical-degree-2g-minus-2`. -/
def lemma_statement : Prop :=
  ∀ g : ℝ, (g - 1) = (2 * g - 2) + 1 - g

theorem target_lemma : lemma_statement := by
  intro g
  ring

end SharpBounds


namespace CrowdSharp.Lemmas

theorem target_lemma : SharpBounds.lemma_statement := SharpBounds.target_lemma

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
