import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Ring.Defs

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — Timelike Future-Cone Inner Product Positivity (a₀ ≥ A ≥ 0 ∧ b₀ ≥ B ≥ 0 ⟹ a₀ b₀ − A B ≥ 0) (`lemma-w6-aczel-timelike-inner-product-nonneg`):
    Verifies that the Minkowski inner product of two future-pointing causal vectors is always nonnegative. -/
def lemma_w6_aczel_timelike_inner_product_nonneg_spec : Prop :=
  ∀ (a0 b0 A B : ℝ), 0 ≤ A → 0 ≤ B → A ≤ a0 → B ≤ b0 → 0 ≤ a0 * b0 - A * B

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : lemma_w6_aczel_timelike_inner_product_nonneg_spec := by
  intro a0 b0 A B hA hB hae hbe
  exact sub_nonneg.mpr (mul_le_mul hae hbe hB (hA.trans hae))
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
