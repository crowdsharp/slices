/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-geom-buser-cheeger-two-sided-sandwich`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-geom-buser-cheeger-two-sided-sandwich/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Two-Sided Cheeger–Buser Sandwich Consistency (h² / 4 ≤ c₁ h + 10 h² for All h ≥ 0)
CrowdSharp Stage 0 structural lemma `lemma-geom-buser-cheeger-two-sided-sandwich` feeding `summit-buser-upper-cheeger-inequality`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-geom-buser-cheeger-two-sided-sandwich`. -/
def lemma_statement : Prop :=
  ∀ h c1 : ℝ, 0 ≤ h → 0 ≤ c1 → (1 : ℝ) / 4 * h ^ 2 ≤ c1 * h + 10 * h ^ 2

theorem target_lemma : lemma_statement := by
  intro h c hh hc
  nlinarith only [mul_nonneg hc hh, sq_nonneg h]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_lemma
