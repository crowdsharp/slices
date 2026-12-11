import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Lovász Pentagon Shannon Capacity Θ(C₅)² = 5 (C₅ ⊠ C₅ Has α = 5, Matching ϑ(C₅) = √5 Exactly!)
CrowdSharp Stage 0 structural lemma `lemma-code-lovasz-pentagon-sqrt5-sandwich` feeding `summit-shannon-capacity-cycles`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-code-lovasz-pentagon-sqrt5-sandwich`. -/
def lemma_statement : Prop :=
  ∀ th : ℝ, 0 ≤ th → th ^ 2 = 5 → (2 : ℝ) < th ∧ th < (9 : ℝ) / 4

theorem target_lemma : lemma_statement := by

  intro th ht hh
  constructor
  · by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ th + 2 by linarith)]
  · by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ th + 9/4 by linarith)]


end SharpBounds

#print axioms SharpBounds.target_lemma
