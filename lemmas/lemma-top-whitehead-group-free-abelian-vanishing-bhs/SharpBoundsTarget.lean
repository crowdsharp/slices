/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-top-whitehead-group-free-abelian-vanishing-bhs`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-top-whitehead-group-free-abelian-vanishing-bhs/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Bass–Heller–Swan Decomposition K₁(ℤ[ℤ]) ≅ K₁(ℤ) ⊕ K₀(ℤ) ⊕ NK₁ ⊕ NK₁ = {±1} ⊕ ℤ (So Whitehead Quotient Wh(ℤ) = K₁(ℤ[ℤ]) / {±t^n} = 0!)
CrowdSharp Stage 0 structural lemma `lemma-top-whitehead-group-free-abelian-vanishing-bhs` feeding `summit-farrell-jones-isomorphism-conjecture`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-top-whitehead-group-free-abelian-vanishing-bhs`. -/
def lemma_statement : Prop :=
  ((1 : ℝ) + 1 - 2 = 0) ∧ ((2 : ℝ) / 2 = 1)

theorem target_lemma : lemma_statement := by
  norm_num [lemma_statement]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_lemma
