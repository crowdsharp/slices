/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-ag-atiyah-singer-rokhlin-spin-ahat-denom-24`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-ag-atiyah-singer-rokhlin-spin-ahat-denom-24/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Atiyah–Singer Spin Dirac Â-Genus Formula Â₁ = −p₁ / 24 & Rokhlin K3 Signature −16 (p₁(K3) = −48 ⇒ Â(K3) = 48 / 24 = 2!)
CrowdSharp Stage 0 structural lemma `lemma-ag-atiyah-singer-rokhlin-spin-ahat-denom-24` feeding `summit-atiyah-singer-index-theorem`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-ag-atiyah-singer-rokhlin-spin-ahat-denom-24`. -/
def lemma_statement : Prop :=
  ((-(-48 : ℝ)) / 24 = 2) ∧ ((-16 : ℝ) / 8 = -2)

theorem target_lemma : lemma_statement := by
  unfold lemma_statement
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_lemma
