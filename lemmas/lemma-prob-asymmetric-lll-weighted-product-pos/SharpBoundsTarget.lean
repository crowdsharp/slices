/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.prob_asymmetric_lll_weighted_product_pos : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : prob_asymmetric_lll_weighted_product_pos := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-prob-asymmetric-lll-weighted-product-pos`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-prob-asymmetric-lll-weighted-product-pos/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Asymmetric Lovász Local Lemma Positive Avoidance Floor: ∀ x ∈ (0, 1), 1 − x > 0
CrowdSharp Structural Lemma `lemma-prob-asymmetric-lll-weighted-product-pos` (Probabilistic Combinatorics & Percolation — `summit-lovasz-local-lemma-asymmetric`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-prob-asymmetric-lll-weighted-product-pos`. -/
def prob_asymmetric_lll_weighted_product_pos : Prop :=
  ∀ x₁ x₂ : ℝ, x₁ < 1 → x₂ < 1 → 0 < (1 - x₁) * (1 - x₂)

theorem target_lemma : prob_asymmetric_lll_weighted_product_pos := by
  intro x y hx hy
  exact mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
