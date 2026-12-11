/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w6_chebyshev_pair_product_nonneg_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w6_chebyshev_pair_product_nonneg_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w6-chebyshev-pair-product-nonneg`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w6-chebyshev-pair-product-nonneg/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Order.Fin.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — Co-Monotone Pairwise Product Nonnegativity ((a_i − a_j)(b_i − b_j) ≥ 0) (`lemma-w6-chebyshev-pair-product-nonneg`):
    Certifies that every term of Chebyshev's double sum is nonnegative. -/
def lemma_w6_chebyshev_pair_product_nonneg_spec : Prop :=
  ∀ (n : ℕ) (a b : Fin n → ℝ), Monotone a → Monotone b →
    ∀ i j : Fin n, 0 ≤ (a i - a j) * (b i - b j)

theorem target_lemma : lemma_w6_chebyshev_pair_product_nonneg_spec := by
  intro n a b ha hb i j
  rcases le_total i j with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (ha h)) (sub_nonpos.mpr (hb h))
  · exact mul_nonneg (sub_nonneg.mpr (ha h)) (sub_nonneg.mpr (hb h))

#print axioms target_lemma

end CrowdSharp.Lemmas
