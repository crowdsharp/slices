import Mathlib.Basic.Real.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_neyman_pearson_pointwise_sign/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Neyman–Pearson Pointwise Lagrangian Nonnegativity ((φ★ − φ)(p₁ − k p₀) ≥ 0) (`lemma-neyman-pearson-pointwise-sign`): Proves the 3-branch pointwise inequality at the heart of Neyman–Pearson: whether p₁ > k p₀ (both factors ≥ 0), p₁ < k p₀ (both factors ≤ 0), or p₁ = k p₀ (second factor = 0), the product (φ★ − φ)(p₁ − k p₀) is always ≥ 0. -/
def lemma_neyman_pearson_pointwise_sign_spec : Prop :=
  ∀ (p0 p1 phiStar phi k : ℝ),
    0 ≤ phi → phi ≤ 1 →
    (k * p0 < p1 → phiStar = 1) →
    (p1 < k * p0 → phiStar = 0) →
    0 ≤ (phiStar - phi) * (p1 - k * p0)

private theorem threshold_product_nonneg (p0 p1 a b k : ℝ) (hb : 0 ≤ b) (hb₁ : b ≤ 1)
    (h₁ : k * p0 < p1 → a = 1) (h₀ : p1 < k * p0 → a = 0) :
    0 ≤ (a - b) * (p1 - k * p0) := by
  rcases lt_trichotomy (k * p0) p1 with h | h | h
  · rw [h₁ h]
    exact mul_nonneg (sub_nonneg.mpr hb₁) (sub_nonneg.mpr h.le)
  · rw [h, sub_self, mul_zero]
  · rw [h₀ h]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hb) (sub_nonpos.mpr h.le)

theorem target_lemma : lemma_neyman_pearson_pointwise_sign_spec := by
  intro p0 p1 a b k hb hb₁ h₁ h₀
  exact threshold_product_nonneg p0 p1 a b k hb hb₁ h₁ h₀

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
